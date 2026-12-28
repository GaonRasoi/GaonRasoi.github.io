/**
 * ============================================================================
 * GAON RASOI - HYPERLOCAL VILLAGE FOOD DELIVERY BACKEND (Express + MongoDB)
 * ============================================================================
 * Audited & Production-Ready for Render Free Tier + MongoDB Atlas Free Tier.
 * Modules:
 *  1. Public Store, Veg/Non-Veg & Stock-Aware Menu, Coupon Validation, COD Orders
 *  2. Admin Auth (Timing-Safe Password + Stateless HMAC Token + Rate Limiter)
 *  3. Live Orders + Manual Phone Orders + Rider Assignment + Cancel/Admin Notes
 *  4. Delivery Rider Management + Cash vs UPI COD Reconciliation & Settlement
 *  5. Menu, Making Cost Margin & Optional Auto-Decrement Stock Counter
 *  6. IST Profit Analytics, Daily Shop Expenses & Top-Selling Items
 *  7. Customers CRM Directory, Promo Coupons, Store Settings & Blocked Numbers
 */

require('dotenv').config();
const crypto = require('crypto');
const https = require('https');
const zlib = require('zlib');
const express = require('express');
const cors = require('cors');
const mongoose = require('mongoose');

const MAX_SAVED_ADDRESSES = 20;

const app = express();
const PORT = process.env.PORT || 5000;

// ----------------------------------------------------------------------------
// 1. ENVIRONMENT & SECURITY HELPERS
// ----------------------------------------------------------------------------

const DEFAULT_PRODUCTION_ORIGINS = [
  'https://gaonrasoi.pages.dev',
  'https://gaonrasoi.github.io',
];

const allowedOrigins = [
  ...new Set([
    ...DEFAULT_PRODUCTION_ORIGINS,
    ...(process.env.ALLOWED_ORIGIN || process.env.ALLOWED_ORIGINS || '')
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean)
      .map((entry) => {
        try {
          return new URL(entry).origin;
        } catch {
          return entry.replace(/\/+$/, '');
        }
      }),
  ]),
];

app.disable('x-powered-by');
app.set('trust proxy', 1);

app.use((req, res, next) => {
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('X-Frame-Options', 'DENY');
  res.setHeader('Referrer-Policy', 'strict-origin-when-cross-origin');
  next();
});

app.use(express.json({ limit: '2mb' }));

app.use(
  cors({
    origin: function (origin, callback) {
      if (!origin) return callback(null, true);
      if (/^http:\/\/(localhost|127\.0\.0\.1)(:\d+)?$/.test(origin)) {
        return callback(null, true);
      }
      if (/^https:\/\/([a-z0-9-]+\.)?gaonrasoi\.pages\.dev$/.test(origin)) {
        return callback(null, true);
      }
      if (allowedOrigins.includes(origin)) {
        return callback(null, true);
      }
      return callback(new Error(`CORS blocked for origin: ${origin}`));
    },
    methods: ['GET', 'POST', 'PUT', 'PATCH', 'DELETE', 'OPTIONS'],
    allowedHeaders: ['Content-Type', 'Authorization', 'X-Order-Token', 'X-Shop-Id', 'X-Customer-Pin-Token', 'X-Customer-Session', 'If-None-Match'],
    exposedHeaders: ['ETag'],
  })
);

// Zero-dependency Gzip compression middleware (reduces JSON payload size by ~85% on mobile data)
app.use((req, res, next) => {
  const acceptEnc = String(req.headers['accept-encoding'] || '');
  if (!/\bgzip\b/i.test(acceptEnc) || req.method === 'HEAD') return next();
  const origJson = res.json.bind(res);
  res.json = function compressedJson(body) {
    if (res.headersSent || res.statusCode === 204 || res.statusCode === 304) {
      return origJson(body);
    }
    try {
      const rawStr = JSON.stringify(body);
      if (Buffer.byteLength(rawStr, 'utf8') < 1024) {
        return origJson(body);
      }
      const gz = zlib.gzipSync(rawStr, { level: 6 });
      res.setHeader('Content-Type', 'application/json; charset=utf-8');
      res.setHeader('Content-Encoding', 'gzip');
      res.setHeader('Vary', 'Accept-Encoding');
      res.setHeader('Content-Length', gz.length);
      return res.send(gz);
    } catch {
      return origJson(body);
    }
  };
  next();
});

function isEtagMatch(headerVal, currentEtag) {
  if (!headerVal || !currentEtag) return false;
  const cleanCurrent = String(currentEtag).trim().replace(/^[Ww]\//, '');
  return String(headerVal)
    .split(',')
    .some((tag) => {
      const t = tag.trim();
      return t === '*' || t.replace(/^[Ww]\//, '') === cleanCurrent;
    });
}

// ----------------------------------------------------------------------------
// ZERO-DEPENDENCY RAM SUPER-CACHE + STAMPEDE SHIELD FOR PUBLIC MENU & MARKETPLACE
// Protects MongoDB Atlas Free (100 ops/sec) & Render Free (0.1 CPU / 512MB RAM)
// during heavy village/town traffic surges while staying 100% consistent on every edit!
// ----------------------------------------------------------------------------
const PUBLIC_READ_CACHE_TTL_MS = 12 * 1000; // 12s auto-refresh safety net
const PUBLIC_STORE_CACHE_MAX_KEYS = 150; // Strict ~15 MB RAM ceiling across 150 shops

let _publicMarketplaceCache = null; // { etag, jsonStr, gzipBuf, expiresAt }
let _publicMarketplaceInFlight = null;
const _publicStoreCacheMap = new Map(); // cacheKey -> { shopIdStr, etag, stableJsonTail, expiresAt }
const _publicStoreInFlightMap = new Map();
const _publicBazaarCacheMap = new Map(); // villageCacheKey -> { etag, stableJsonTail, lastBuiltSecond, cachedFullJsonStr, cachedGzipBuf, expiresAt }
const _publicBazaarInFlightMap = new Map();
let _cachedBrandConfig = null; // branding plus explicitly configured billingBands

const BILLING_FEE_KEYS = ['handling', 'packaging', 'platform', 'deliveryPartner'];
const BILLING_ALL_KEYS = [...BILLING_FEE_KEYS, 'gst'];
const BILLING_GST_BASES = ['items', ...BILLING_FEE_KEYS];

function roundMoney(value) {
  return Math.round((Number(value) + Number.EPSILON) * 100) / 100;
}

function validateBillingBands(rawBands) {
  if (!Array.isArray(rawBands)) return { ok: false, error: 'Billing bands must be an array.' };
  const bands = [];
  for (let i = 0; i < rawBands.length; i += 1) {
    const row = rawBands[i];
    if (!row || typeof row !== 'object') return { ok: false, error: `Band ${i + 1} is invalid.` };
    if (row.minSubtotal === '' || row.minSubtotal === null || row.minSubtotal === undefined || row.maxSubtotal === '' || row.maxSubtotal === null || row.maxSubtotal === undefined) {
      return { ok: false, error: `Band ${i + 1}: both subtotal boundaries are required.` };
    }
    const min = Number(row.minSubtotal);
    const max = Number(row.maxSubtotal);
    if (!Number.isSafeInteger(min) || !Number.isSafeInteger(max) || min < 0 || max < min || max > 100000000) {
      return { ok: false, error: `Band ${i + 1}: enter whole-rupee bounds with From ≤ To.` };
    }
    const out = { id: String(row.id || crypto.randomUUID()).slice(0, 64), minSubtotal: min, maxSubtotal: max, fees: {} };
    for (const key of BILLING_FEE_KEYS) {
      const fee = row.fees?.[key];
      if (!fee || fee.value === null || fee.value === undefined || (typeof fee.value === 'string' && fee.value.trim() === '')) {
        out.fees[key] = null;
        continue;
      }
      const value = Number(fee.value);
      const mode = String(fee.mode || '').toUpperCase();
      if (!Number.isFinite(value) || value < 0 || value > 10000000 || !['FIXED', 'PERCENT'].includes(mode) || (mode === 'PERCENT' && value > 100)) {
        return { ok: false, error: `Band ${i + 1}: ${key} fee must have a valid amount and mode.` };
      }
      const visible = fee.visible !== false;
      const displayMode = visible ? 'LINE' : String(fee.displayMode || '').toUpperCase();
      const groupInto = String(fee.groupInto || '').trim();
      if (!visible && (displayMode !== 'GROUP' || !BILLING_FEE_KEYS.includes(groupInto) || groupInto === key)) {
        return { ok: false, error: `Band ${i + 1}: a hidden ${key} fee must be grouped into another visible fee line.` };
      }
      out.fees[key] = {
        mode, value: roundMoney(value), visible,
        labelHi: String(fee.labelHi || '').trim().slice(0, 80),
        labelEn: String(fee.labelEn || '').trim().slice(0, 80),
        displayMode: visible ? 'LINE' : 'GROUP', groupInto: visible ? '' : groupInto,
      };
    }
    const gst = row.fees?.gst;
    if (!gst || gst.rate === null || gst.rate === undefined || (typeof gst.rate === 'string' && gst.rate.trim() === '')) {
      out.fees.gst = null;
    } else {
      const rate = Number(gst.rate);
      const bases = Array.isArray(gst.taxableBases) ? [...new Set(gst.taxableBases.map(String))] : [];
      if (!Number.isFinite(rate) || rate < 0 || rate > 100 || bases.some((b) => !BILLING_GST_BASES.includes(b)) || (rate > 0 && bases.length === 0)) {
        return { ok: false, error: `Band ${i + 1}: GST needs a valid rate and at least one taxable base.` };
      }
      const visible = gst.visible !== false;
      const groupInto = String(gst.groupInto || '').trim();
      if (!visible && (!BILLING_FEE_KEYS.includes(groupInto))) {
        return { ok: false, error: `Band ${i + 1}: hidden GST must be grouped into a visible fee line.` };
      }
      out.fees.gst = {
        rate: roundMoney(rate), taxableBases: bases, visible,
        labelHi: String(gst.labelHi || '').trim().slice(0, 80),
        labelEn: String(gst.labelEn || '').trim().slice(0, 80),
        displayMode: visible ? 'LINE' : 'GROUP', groupInto: visible ? '' : groupInto,
      };
    }
    for (const key of BILLING_FEE_KEYS) {
      const cfg = out.fees[key];
      if (cfg && !cfg.visible) {
        const target = out.fees[cfg.groupInto];
        if (!target || !target.visible) return { ok: false, error: `Band ${i + 1}: ${key} must group into another configured, visible fee.` };
      }
    }
    const gstCfg = out.fees.gst;
    if (gstCfg && !gstCfg.visible) {
      const target = out.fees[gstCfg.groupInto];
      if (!target || !target.visible) return { ok: false, error: `Band ${i + 1}: GST must group into another configured, visible fee.` };
    }
    bands.push(out);
  }
  const ids = bands.map((b) => b.id);
  if (new Set(ids).size !== ids.length) return { ok: false, error: 'Each billing band must have a unique id.' };
  const sorted = [...bands].sort((a, b) => a.minSubtotal - b.minSubtotal || a.maxSubtotal - b.maxSubtotal);
  if (sorted.length && sorted[0].minSubtotal !== 0) {
    return { ok: false, error: 'Billing bands must start at ₹0 so smaller orders are not left uncovered.' };
  }
  for (let i = 1; i < sorted.length; i += 1) {
    if (sorted[i].minSubtotal <= sorted[i - 1].maxSubtotal) {
      return { ok: false, error: `Bands overlap: ₹${sorted[i - 1].minSubtotal}–₹${sorted[i - 1].maxSubtotal} and ₹${sorted[i].minSubtotal}–₹${sorted[i].maxSubtotal}.` };
    }
    if (sorted[i].minSubtotal > sorted[i - 1].maxSubtotal + 1) {
      return { ok: false, error: `Gap between bands: ₹${sorted[i - 1].maxSubtotal} के बाद अगला स्लैब ₹${sorted[i].minSubtotal} से शुरू होता है। Gaps रोकने के लिए सीमाएँ लगातार रखें.` };
    }
  }
  return { ok: true, bands: sorted };
}

function computeOrderBillCharges(subtotal, settings, { discountAmount = 0 } = {}) {
  const itemSubtotal = roundMoney(Math.max(0, Number(subtotal) || 0));
  const discount = roundMoney(Math.min(itemSubtotal, Math.max(0, Number(discountAmount) || 0)));
  const netItems = roundMoney(itemSubtotal - discount);
  const bands = Array.isArray(settings?.billingBands) ? settings.billingBands : [];
  const band = bands.find((b) => netItems >= Number(b.minSubtotal) && netItems <= Number(b.maxSubtotal))
    || (bands.length && netItems > Number(bands[bands.length - 1].maxSubtotal) ? bands[bands.length - 1] : null)
    || (!Number.isInteger(netItems) ? [...bands].reverse().find((b) => netItems > Number(b.maxSubtotal)) : null);
  // An empty fee table means no extra fees/taxes have been configured, not that
  // customer orders should be blocked: safely charge only the discounted item subtotal.
  // Keep failing closed when an existing, non-empty table has an uncovered subtotal.
  if (itemSubtotal > 0 && bands.length > 0 && !band) {
    return { errorCode: 'BILLING_BAND_UNCOVERED', error: `No billing band covers the discounted item subtotal ₹${netItems}.` };
  }
  const feeBreakdown = [];
  const amounts = { handling: 0, packaging: 0, platform: 0, deliveryPartner: 0, gst: 0 };
  const feeConfigs = band?.fees || {};
  for (const key of BILLING_FEE_KEYS) {
    const cfg = feeConfigs[key];
    if (!cfg) continue;
    amounts[key] = roundMoney(cfg.mode === 'PERCENT' ? netItems * Number(cfg.value) / 100 : Number(cfg.value));
    feeBreakdown.push({ key, amount: amounts[key], mode: cfg.mode, value: cfg.value, labelHi: cfg.labelHi, labelEn: cfg.labelEn, visible: cfg.visible !== false, displayMode: cfg.displayMode || 'LINE', groupInto: cfg.groupInto || '' });
  }
  const gst = feeConfigs.gst;
  if (settings?.gstEnabled === true && gst && Number(gst.rate) > 0) {
    const bases = Array.isArray(gst.taxableBases) ? gst.taxableBases : [];
    const taxableAmount = roundMoney(bases.reduce((sum, base) => sum + (base === 'items' ? netItems : amounts[base] || 0), 0));
    amounts.gst = roundMoney(taxableAmount * Number(gst.rate) / 100);
    feeBreakdown.push({ key: 'gst', amount: amounts.gst, mode: 'PERCENT', value: gst.rate, taxableAmount, taxableBases: bases, labelHi: gst.labelHi, labelEn: gst.labelEn, visible: gst.visible !== false, displayMode: gst.displayMode || 'LINE', groupInto: gst.groupInto || '' });
  }
  const totalBillFees = roundMoney(Object.values(amounts).reduce((sum, amount) => sum + amount, 0));
  return {
    bandId: band?.id || '', feeBreakdown, amounts,
    packagingCharge: amounts.packaging, handlingFee: amounts.handling,
    smallCartFee: 0, smallCartThreshold: 0,
    customerPlatformFee: amounts.platform, customerPlatformFeeMrp: amounts.platform,
    deliveryCharge: amounts.deliveryPartner, baseDeliveryCharge: amounts.deliveryPartner,
    totalBillFees, totalAmount: roundMoney(netItems + totalBillFees),
  };
}

function recomputeGstOnFeeChange(pricing, subtotal, discountAmount = 0, settings = {}) {
  if (!pricing || !Array.isArray(pricing.feeBreakdown)) return 0;
  const gstIndex = pricing.feeBreakdown.findIndex((fee) => fee?.key === 'gst');
  const gstFee = gstIndex >= 0 ? pricing.feeBreakdown[gstIndex] : null;
  const priorGst = Number(gstFee?.amount || 0);
  let nextGst = 0;
  if (settings?.gstEnabled === true && gstFee && Number(gstFee.value) > 0) {
    const netItems = roundMoney(Math.max(0, Number(subtotal || 0) - Number(discountAmount || 0)));
    const deliveryBase = pricing.feeBreakdown.find((fee) => fee?.key === 'deliveryPartner');
    const bases = Array.isArray(gstFee.taxableBases) ? gstFee.taxableBases : [];
    const values = {
      handling: Number(pricing.handlingFee || 0),
      packaging: Number(pricing.packagingCharge || 0),
      platform: Number(pricing.customerPlatformFee || 0),
      deliveryPartner: Number(deliveryBase?.amount ?? pricing.baseDeliveryCharge ?? 0),
    };
    const taxableAmount = roundMoney(bases.reduce((sum, base) => sum + (base === 'items' ? netItems : values[base] || 0), 0));
    nextGst = roundMoney(taxableAmount * Number(gstFee.value) / 100);
    gstFee.amount = nextGst;
    gstFee.taxableAmount = taxableAmount;
  } else if (gstIndex >= 0) {
    pricing.feeBreakdown.splice(gstIndex, 1);
  }
  pricing.totalAmount = roundMoney(Math.max(0, Number(pricing.totalAmount || 0) - priorGst + nextGst));
  return nextGst;
}

function validGpsPair(lat, lng) {
  if (lat === null || lat === undefined || lat === '' || lng === null || lng === undefined || lng === '') return false;
  return Number.isFinite(Number(lat)) && Number(lat) >= -90 && Number(lat) <= 90 &&
    Number.isFinite(Number(lng)) && Number(lng) >= -180 && Number(lng) <= 180;
}

function getEffectiveDistanceConfig(shop, globalBrand, includeRiderPayout = false) {
  // Flat customer billing has precedence over all distance-delivery rules.
  if (shop?.useCustomCustomerBilling === true) {
    return {
      distanceDeliveryEnabled: false, roadFactor: null, basePetrolPrice: null,
      currentPetrolPrice: null, bikeMileageKmPerL: null,
      rainNightSurgeEnabled: false, rainNightSurgeAmount: null, distanceSlabs: [],
    };
  }
  const source = shop?.useCustomDistanceDelivery === true
    ? (shop.customDistanceDelivery && typeof shop.customDistanceDelivery === 'object' ? shop.customDistanceDelivery : {})
    : (globalBrand || {});
  return {
    distanceDeliveryEnabled: source.distanceDeliveryEnabled === true,
    roadFactor: source.roadFactor ?? null,
    basePetrolPrice: source.basePetrolPrice ?? null,
    currentPetrolPrice: source.currentPetrolPrice ?? null,
    bikeMileageKmPerL: source.bikeMileageKmPerL ?? null,
    rainNightSurgeEnabled: source.rainNightSurgeEnabled === true,
    rainNightSurgeAmount: source.rainNightSurgeAmount ?? null,
    distanceSlabs: Array.isArray(source.distanceSlabs)
      ? source.distanceSlabs.map((slab) => {
          if (!slab || typeof slab !== 'object') return slab;
          if (includeRiderPayout) return slab;
          const { riderPayout: _privateRiderPayout, ...publicSlab } = slab;
          return publicSlab;
        })
      : [],
  };
}

function getEffectiveBillingBands(shop, globalBrand) {
  if (shop?.useCustomCustomerBilling === true) {
    return [{ id: 'custom-flat', minSubtotal: 0, maxSubtotal: 999999999, fees: {
      handling: { mode: 'FIXED', value: 0 },
      packaging: { mode: 'FIXED', value: 0 },
      platform: { mode: 'FIXED', value: Math.max(0, Number(shop.customPlatformFee || 0)), labelHi: 'प्लेटफ़ॉर्म शुल्क', labelEn: 'Platform fee' },
      deliveryPartner: { mode: 'FIXED', value: Math.max(0, Number(shop.customDeliveryFee || 0)), labelHi: 'डिलीवरी-पार्टनर शुल्क', labelEn: 'Delivery-partner fee' },
    } }];
  }
  if (shop?.useCustomBillingBands === true) {
    return Array.isArray(shop.customBillingBands)
      ? shop.customBillingBands.map((band) => ({ ...band, fees: { ...(band?.fees || {}), gst: null } }))
      : [];
  }
  return Array.isArray(globalBrand?.billingBands) ? globalBrand.billingBands : [];
}

function validateAndNormalizeShopDistanceConfig(rawConfig) {
  const checked = validateDistanceConfig(rawConfig && typeof rawConfig === 'object' ? rawConfig : {});
  if (!checked.ok) return checked;
  return { ok: true, config: {
    distanceDeliveryEnabled: false, roadFactor: null, basePetrolPrice: null, currentPetrolPrice: null,
    bikeMileageKmPerL: null, rainNightSurgeEnabled: false, rainNightSurgeAmount: null, distanceSlabs: [],
    ...checked.config,
  } };
}

function validateAndNormalizeShopBillingBands(rawBands) {
  const checked = validateBillingBands(rawBands);
  if (!checked.ok) return checked;
  return { ok: true, bands: checked.bands.map((band) => ({ ...band, fees: { ...band.fees, gst: null } })) };
}

function getDistanceDeliveryQuote(shop, customerGps, config, subtotal) {
  if (shop?.useCustomCustomerBilling === true) return { active: false };
  const slabs = Array.isArray(config?.distanceSlabs) ? config.distanceSlabs : [];
  const roadFactor = Number(config?.roadFactor);
  const validSlabs = slabs.map((slab) => ({
    minKm: Number(slab?.minKm), maxKm: Number(slab?.maxKm),
    customerDeliveryFee: Number(slab?.customerDeliveryFee), platformFee: Number(slab?.platformFee),
    minOrderAmount: Number(slab?.minOrderAmount), riderPayout: Number(slab?.riderPayout),
  })).filter((slab) => Object.values(slab).every(Number.isFinite) && slab.minKm >= 0 && slab.maxKm > slab.minKm &&
    slab.customerDeliveryFee >= 0 && slab.platformFee >= 0 && slab.minOrderAmount >= 0 && slab.riderPayout >= 0)
    .sort((a, b) => a.minKm - b.minKm || a.maxKm - b.maxKm);
  if (config?.distanceDeliveryEnabled !== true || validSlabs.length === 0 || !Number.isFinite(roadFactor) || roadFactor <= 0 ||
      !validGpsPair(shop?.lat, shop?.lng) || !validGpsPair(customerGps?.lat, customerGps?.lng)) return { active: false };

  const straightMeters = haversineDistanceMeters(Number(shop.lat), Number(shop.lng), Number(customerGps.lat), Number(customerGps.lng));
  const distanceKm = (straightMeters * roadFactor) / 1000;
  const village = shop.villageId;
  if (village && !(village.centerLat == null && village.centerLng == null) &&
      village.centerLat != null && village.centerLng != null && Number.isFinite(Number(village.centerLat)) && Number.isFinite(Number(village.centerLng))) {
    const serviceAreaDistanceMeters = haversineDistanceMeters(Number(customerGps.lat), Number(customerGps.lng), Number(village.centerLat), Number(village.centerLng));
    const serviceRadiusKm = Number(village.serviceRadiusKm || 4);
    if (!Number.isFinite(serviceAreaDistanceMeters) || serviceAreaDistanceMeters > serviceRadiusKm * 1000) {
      return { active: true, error: `माफ़ करें, आपकी लोकेशन चुने गए सेवा क्षेत्र के दायरे (${serviceRadiusKm} km) से बाहर है।`, code: 'OUTSIDE_SERVICE_AREA', distanceKm };
    }
  }
  const shopRadiusKm = Number(shop.deliveryRadiusKm);
  if (Number.isFinite(shopRadiusKm) && shopRadiusKm > 0 && straightMeters > shopRadiusKm * 1000) {
    return { active: true, error: `माफ़ करें, आपकी लोकेशन इस दुकान के डिलीवरी दायरे (${shopRadiusKm} km) से बाहर है।`, code: 'OUTSIDE_SHOP_RADIUS', distanceKm };
  }

  const highestSlab = validSlabs[validSlabs.length - 1];
  const slab = validSlabs.find((row) => distanceKm >= row.minKm &&
    (distanceKm < row.maxKm || (row === highestSlab && distanceKm === row.maxKm)));
  if (!slab) return { active: true, error: `इस दूरी (${distanceKm.toFixed(1)} km) के लिए डिलीवरी स्लैब उपलब्ध नहीं है।`, code: 'DISTANCE_SLAB_UNCOVERED', distanceKm };
  if (slab.minOrderAmount > 0 && Number(subtotal) < slab.minOrderAmount) {
    return { active: true, error: `इस दूरी के लिए न्यूनतम ऑर्डर ₹${slab.minOrderAmount} है।`, code: 'DISTANCE_MIN_ORDER_NOT_MET', distanceKm, minOrderAmount: slab.minOrderAmount };
  }
  const basePetrolPrice = Number(config?.basePetrolPrice);
  const currentPetrolPrice = Number(config?.currentPetrolPrice);
  const mileage = Number(config?.bikeMileageKmPerL);
  const fuelInputsPresent = [config?.basePetrolPrice, config?.currentPetrolPrice, config?.bikeMileageKmPerL]
    .every((value) => value !== null && value !== undefined && value !== '' && Number.isFinite(Number(value)));
  const fuelSurcharge = fuelInputsPresent && basePetrolPrice > 0 && currentPetrolPrice > basePetrolPrice && mileage > 0
    ? Math.round(distanceKm * (((currentPetrolPrice - basePetrolPrice) / mileage) * 2)) : 0;
  const hasSurgeAmount = config?.rainNightSurgeAmount !== null && config?.rainNightSurgeAmount !== undefined && config?.rainNightSurgeAmount !== '' && Number.isFinite(Number(config.rainNightSurgeAmount));
  const surgeAmount = config?.rainNightSurgeEnabled === true && hasSurgeAmount && Number(config.rainNightSurgeAmount) > 0
    ? Math.round(Number(config.rainNightSurgeAmount)) : 0;
  return {
    active: true, distanceKm, slab, fuelSurcharge, surgeAmount,
    customerDeliveryFee: slab.customerDeliveryFee, platformFee: slab.platformFee,
    riderPayout: slab.riderPayout + fuelSurcharge + surgeAmount,
    deliveryCharge: slab.customerDeliveryFee + fuelSurcharge + surgeAmount,
  };
}

function compareClientDistanceQuote(clientQuote, serverQuote) {
  if (!serverQuote?.active) return true;
  if (!clientQuote || typeof clientQuote !== 'object') return false;
  const checks = [
    ['distanceKm', serverQuote.distanceKm, 0.01],
    ['customerDeliveryFee', serverQuote.customerDeliveryFee, 0.01],
    ['platformFee', serverQuote.platformFee, 0.01],
    ['fuelSurcharge', serverQuote.fuelSurcharge, 0.01],
    ['surgeAmount', serverQuote.surgeAmount, 0.01],
  ];
  return checks.every(([key, expected, tolerance]) => Number.isFinite(Number(clientQuote[key])) && Math.abs(Number(clientQuote[key]) - expected) <= tolerance);
}

function invalidatePublicReadCache(shopId = null) {
  _publicMarketplaceCache = null;
  _publicBazaarCacheMap.clear();
  if (!shopId) {
    _publicStoreCacheMap.clear();
    return;
  }
  const targetId = String(shopId);
  for (const [k, entry] of _publicStoreCacheMap.entries()) {
    if (!entry || entry.shopIdStr === targetId || k === 'default') {
      _publicStoreCacheMap.delete(k);
    }
  }
}

function normalizeIndianPhone(raw) {
  if (typeof raw !== 'string' && typeof raw !== 'number') return '';
  let digits = String(raw).replace(/\D/g, '');
  if (digits.length === 12 && digits.startsWith('91')) {
    digits = digits.slice(2);
  } else if (digits.length === 11 && digits.startsWith('0')) {
    digits = digits.slice(1);
  }
  return /^[6-9]\d{9}$/.test(digits) ? digits : '';
}

function slugifyText(raw, fallback = 'item') {
  const base = String(raw || '')
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, '-')
    .replace(/^-+|-+$/g, '')
    .slice(0, 48);
  return base || fallback;
}

function hashVendorPassword(plain) {
  const salt = crypto.randomBytes(16).toString('hex');
  const derived = crypto.scryptSync(String(plain), salt, 64).toString('hex');
  return `${salt}:${derived}`;
}

function verifyVendorPassword(plain, stored) {
  if (!plain || !stored || typeof stored !== 'string' || !stored.includes(':')) return false;
  const [salt, expectedHex] = stored.split(':');
  if (!salt || !expectedHex) return false;
  try {
    const actualBuf = crypto.scryptSync(String(plain), salt, 64);
    const expectedBuf = Buffer.from(expectedHex, 'hex');
    return actualBuf.length === expectedBuf.length && crypto.timingSafeEqual(actualBuf, expectedBuf);
  } catch {
    return false;
  }
}

function safeCompareStrings(a, b) {
  const hashA = crypto.createHash('sha256').update(String(a)).digest();
  const hashB = crypto.createHash('sha256').update(String(b)).digest();
  return crypto.timingSafeEqual(hashA, hashB);
}

function getTokenSecret() {
  if (process.env.TOKEN_SECRET) return process.env.TOKEN_SECRET;
  if (process.env.ADMIN_TOKEN_SECRET) return process.env.ADMIN_TOKEN_SECRET;
  const pwd = process.env.ADMIN_PASSWORD || '';
  return crypto.createHash('sha256').update(`gaon-rasoi-secret:${pwd}`).digest('hex');
}

if (!process.env.TOKEN_SECRET && !process.env.ADMIN_TOKEN_SECRET) {
  console.warn(
    '[SECURITY] TOKEN_SECRET is not set. Tokens are derived from ADMIN_PASSWORD, which is weak. ' +
      'Set a long random TOKEN_SECRET env var (e.g. `openssl rand -hex 32`). Note: changing it logs everyone out.'
  );
}

const GPS_MAX_ACCURACY_M = 10;
function haversineDistanceMeters(lat1, lng1, lat2, lng2) {
  const R = 6371000;
  const toRad = (d) => (d * Math.PI) / 180;
  const dLat = toRad(lat2 - lat1);
  const dLng = toRad(lng2 - lng1);
  const a =
    Math.sin(dLat / 2) * Math.sin(dLat / 2) +
    Math.cos(toRad(lat1)) * Math.cos(toRad(lat2)) * Math.sin(dLng / 2) * Math.sin(dLng / 2);
  return 2 * R * Math.atan2(Math.sqrt(a), Math.sqrt(1 - a));
}

function validateOrderGps(gpsLocation) {
  if (
    !gpsLocation ||
    typeof gpsLocation.lat !== 'number' ||
    typeof gpsLocation.lng !== 'number' ||
    !Number.isFinite(gpsLocation.lat) ||
    !Number.isFinite(gpsLocation.lng) ||
    Math.abs(gpsLocation.lat) > 90 ||
    Math.abs(gpsLocation.lng) > 180 ||
    (gpsLocation.lat === 0 && gpsLocation.lng === 0)
  ) {
    return { ok: false, error: 'डिलीवरी के लिए आपकी 5–10 मीटर सटीक लाइव GPS लोकेशन ज़रूरी है। कृपया खुले आसमान के नीचे सिर्फ़ 10 सेकंड के लिए जाकर लोकेशन लें।' };
  }
  const acc = gpsLocation.accuracy;
  if (typeof acc !== 'number' || !Number.isFinite(acc) || acc < 0) {
    return { ok: false, error: 'लोकेशन की सटीकता जाँची नहीं जा सकी। कृपया खुले आसमान के नीचे सिर्फ़ 10 सेकंड के लिए जाकर दोबारा लाइव लोकेशन लें।' };
  }
  const pinAdjusted = Boolean(gpsLocation.pinAdjusted);
  // Strict 5–10m GPS accuracy rule: order cannot be placed unless raw phone GPS accuracy <= 10m!
  if (acc > GPS_MAX_ACCURACY_M) {
    return {
      ok: false,
      error: `ऑर्डर लगाने के लिए 5 से 10 मीटर की सटीक GPS लोकेशन ज़रूरी है (अभी ±${Math.round(acc)}m मिली है)। कृपया बाहर खुले आसमान के नीचे सिर्फ़ 10 सेकंड के लिए जाएँ!`,
    };
  }
  if (
    pinAdjusted &&
    typeof gpsLocation.rawLat === 'number' &&
    typeof gpsLocation.rawLng === 'number' &&
    Number.isFinite(gpsLocation.rawLat) &&
    Number.isFinite(gpsLocation.rawLng)
  ) {
    const moveDist = haversineDistanceMeters(gpsLocation.rawLat, gpsLocation.rawLng, gpsLocation.lat, gpsLocation.lng);
    if (moveDist > 250) {
      return {
        ok: false,
        error: 'नक्शे का पिन आपकी लाइव लोकेशन से बहुत दूर (250m से बाहर) खिसकाया गया है। कृपया अपने घर के पास ही पिन रखें।',
      };
    }
  }
  const lat = Number(gpsLocation.lat.toFixed(6));
  const lng = Number(gpsLocation.lng.toFixed(6));
  return {
    ok: true,
    clean: {
      lat,
      lng,
      mapLink: `https://maps.google.com/?q=${lat},${lng}`,
      accuracy: Number(acc.toFixed(1)),
      pinAdjusted,
    },
  };
}

function createAuthToken({ role = 'SUPER_ADMIN', shopId = null, vendorSessionId = '' } = {}) {
  const payload = {
    role,
    shopId: shopId ? String(shopId) : null,
    vendorSessionId: role === 'VENDOR' ? String(vendorSessionId || '') : '',
    iat: Date.now(),
    exp: Date.now() + 24 * 60 * 60 * 1000,
  };
  const payloadB64 = Buffer.from(JSON.stringify(payload)).toString('base64url');
  const signature = crypto
    .createHmac('sha256', getTokenSecret())
    .update(payloadB64)
    .digest('base64url');
  return `${payloadB64}.${signature}`;
}

function createAdminToken() {
  return createAuthToken({ role: 'SUPER_ADMIN', shopId: null });
}

function verifyAdminToken(token) {
  if (!token || typeof token !== 'string') return null;
  const parts = token.split('.');
  if (parts.length !== 2) return null;
  const [payloadB64, sig] = parts;

  const expectedSig = crypto
    .createHmac('sha256', getTokenSecret())
    .update(payloadB64)
    .digest('base64url');

  const sigBuf = Buffer.from(sig);
  const expectedBuf = Buffer.from(expectedSig);
  if (sigBuf.length !== expectedBuf.length || !crypto.timingSafeEqual(sigBuf, expectedBuf)) {
    return null;
  }

  try {
    const payload = JSON.parse(Buffer.from(payloadB64, 'base64url').toString('utf8'));
    if (!payload.exp || Date.now() > payload.exp) return null;
    if (payload.role === 'admin') payload.role = 'SUPER_ADMIN';
    if (payload.role !== 'SUPER_ADMIN' && payload.role !== 'VENDOR') return null;
    if (payload.role === 'VENDOR' && (!payload.shopId || !mongoose.Types.ObjectId.isValid(payload.shopId))) {
      return null;
    }
    return payload;
  } catch {
    return null;
  }
}

const loginAttempts = new Map();
function pruneLoginAttempts() {
  if (loginAttempts.size <= 500) return;
  const now = Date.now();
  for (const [ip, rec] of loginAttempts.entries()) {
    if (now > rec.resetAt) loginAttempts.delete(ip);
  }
}
function checkLoginRateLimit(ip) {
  const now = Date.now();
  const record = loginAttempts.get(ip);
  if (!record || now > record.resetAt) return { allowed: true };
  if (record.count >= 10) {
    return { allowed: false, retryAfterSec: Math.ceil((record.resetAt - now) / 1000) };
  }
  return { allowed: true };
}
function recordFailedLogin(ip) {
  pruneLoginAttempts();
  const now = Date.now();
  const windowMs = 15 * 60 * 1000;
  const record = loginAttempts.get(ip);
  if (!record || now > record.resetAt) {
    loginAttempts.set(ip, { count: 1, resetAt: now + windowMs });
  } else {
    record.count += 1;
  }
}
function clearFailedLogins(ip) {
  loginAttempts.delete(ip);
}

function createRateLimiter({ max, windowMs, errorMessage, skipFailedRequests = false, keyGenerator = (req) => req.ip || 'unknown' }) {
  const hits = new Map();
  return function rateLimiter(req, res, next) {
    const now = Date.now();
    if (hits.size > 1000) {
      for (const [k, rec] of hits.entries()) {
        if (now > rec.resetAt) hits.delete(k);
      }
    }
    const key = String(keyGenerator(req) || 'unknown');
    const rec = hits.get(key);
    if (!rec || now > rec.resetAt) {
      const freshRecord = { count: 1, resetAt: now + windowMs };
      hits.set(key, freshRecord);
      if (skipFailedRequests) res.once('finish', () => {
        if (res.statusCode >= 400 && hits.get(key) === freshRecord) {
          freshRecord.count = Math.max(0, freshRecord.count - 1);
          if (freshRecord.count === 0) hits.delete(key);
        }
      });
      return next();
    }
    if (rec.count >= max) {
      return res.status(429).json({
        code: 'RATE_LIMITED',
        error: errorMessage || 'Too many requests. Please wait a moment and try again.',
      });
    }
    rec.count += 1;
    if (skipFailedRequests) res.once('finish', () => {
      if (res.statusCode >= 400 && hits.get(key) === rec) {
        rec.count = Math.max(0, rec.count - 1);
        if (rec.count === 0) hits.delete(key);
      }
    });
    return next();
  };
}

const orderCreateLimiter = createRateLimiter({
  max: 4,
  windowMs: 10 * 60 * 1000,
  errorMessage: 'सुरक्षा कारणों से अभी थोड़े समय के लिए नए ऑर्डर अस्थायी रूप से रोके गए हैं। कृपया 5–10 मिनट बाद पुनः प्रयास करें।',
  skipFailedRequests: true,
  keyGenerator: (req) => {
    const phone = normalizeIndianPhone(req.body?.phone);
    return phone ? `${req.ip || 'unknown'}:${phone}` : (req.ip || 'unknown');
  },
});
const orderCreateIpSafetyLimiter = createRateLimiter({
  max: 20,
  windowMs: 10 * 60 * 1000,
  errorMessage: 'इस नेटवर्क से अभी बहुत अधिक ऑर्डर किए गए हैं। कृपया थोड़ी देर बाद पुनः प्रयास करें।',
  skipFailedRequests: true,
});
const couponValidateLimiter = createRateLimiter({
  max: 45,
  windowMs: 5 * 60 * 1000,
  errorMessage: 'Too many coupon checks. Please wait a moment.',
});
const orderLookupLimiter = createRateLimiter({
  max: 120,
  windowMs: 5 * 60 * 1000,
  errorMessage: 'Too many order lookup requests. Please wait a moment.',
});
const orderCancelLimiter = createRateLimiter({
  max: 20,
  windowMs: 10 * 60 * 1000,
  errorMessage: 'Too many cancel attempts. Please wait a moment.',
});
const orderHistoryActionLimiter = createRateLimiter({
  max: 25,
  windowMs: 10 * 60 * 1000,
  errorMessage: 'Too many order history actions. Please wait a moment.',
});
const pinVerifyLimiter = createRateLimiter({
  max: 30,
  windowMs: 10 * 60 * 1000,
  errorMessage: 'Too many PIN attempts. Please wait a moment and try again.',
});

function extractOrderTokenSet(req) {
  const tokens = new Set();
  const addVal = (raw) => {
    if (!raw || typeof raw !== 'string') return;
    for (const part of raw.split(',')) {
      const clean = part.trim();
      if (clean && clean.length <= 128) tokens.add(clean);
    }
  };
  addVal(req.headers['x-order-token']);
  if (req.query && typeof req.query.token === 'string') addVal(req.query.token);
  if (req.body && typeof req.body.accessToken === 'string') addVal(req.body.accessToken);
  return tokens;
}

function hasValidOrderToken(order, tokenSet) {
  if (!order || !order.accessToken) return false; // No token = never verified (legacy/manual orders need PIN session)
  if (!tokenSet || tokenSet.size === 0) return false;
  for (const cand of tokenSet) {
    if (safeCompareStrings(cand, order.accessToken)) return true;
  }
  return false;
}

function maskAddressForPrivacy(address) {
  const raw = String(address || '').trim();
  if (!raw) return '';
  if (raw.length <= 6) return '••••••';
  return `${raw.slice(0, 4)}••••${raw.slice(-2)}`;
}

// ----------------------------------------------------------------------------
// CUSTOMER 4-DIGIT PRIVACY PIN (Option 2) — helpers
// PIN is stored as scrypt hash (for verification) + AES-256-GCM ciphertext
// (so Shopkeeper / Super-Admin can view or reset it in Customers CRM).
// Session token is HMAC-signed, 90-day expiry, bound to current PIN version
// so changing/resetting the PIN immediately invalidates old sessions.
// ----------------------------------------------------------------------------
function normalizeCustomerPin(raw) {
  if (typeof raw !== 'string' && typeof raw !== 'number') return '';
  const digits = String(raw).replace(/\D/g, '');
  return /^\d{4}$/.test(digits) ? digits : '';
}

function hashCustomerPin(plain) {
  const salt = crypto.randomBytes(16).toString('hex');
  const derived = crypto.scryptSync(String(plain), salt, 64).toString('hex');
  return `${salt}:${derived}`;
}

function verifyCustomerPin(plain, stored) {
  if (!plain || !stored || typeof stored !== 'string' || !stored.includes(':')) return false;
  const [salt, expectedHex] = stored.split(':');
  if (!salt || !expectedHex) return false;
  try {
    const actualBuf = crypto.scryptSync(String(plain), salt, 64);
    const expectedBuf = Buffer.from(expectedHex, 'hex');
    return actualBuf.length === expectedBuf.length && crypto.timingSafeEqual(actualBuf, expectedBuf);
  } catch {
    return false;
  }
}

function getPinEncryptionKey() {
  return crypto.createHash('sha256').update(getTokenSecret()).digest();
}

function encryptCustomerPinForAdmin(pin) {
  try {
    const iv = crypto.randomBytes(12);
    const cipher = crypto.createCipheriv('aes-256-gcm', getPinEncryptionKey(), iv);
    const ciphertext = Buffer.concat([cipher.update(String(pin), 'utf8'), cipher.final()]);
    const authTag = cipher.getAuthTag();
    return `${iv.toString('base64')}.${authTag.toString('base64')}.${ciphertext.toString('base64')}`;
  } catch {
    return '';
  }
}

function decryptCustomerPinForAdmin(cipherText) {
  try {
    if (!cipherText || typeof cipherText !== 'string') return '';
    const parts = cipherText.split('.');
    if (parts.length !== 3) return '';
    const iv = Buffer.from(parts[0], 'base64');
    const authTag = Buffer.from(parts[1], 'base64');
    const ciphertext = Buffer.from(parts[2], 'base64');
    const decipher = crypto.createDecipheriv('aes-256-gcm', getPinEncryptionKey(), iv);
    decipher.setAuthTag(authTag);
    return Buffer.concat([decipher.update(ciphertext), decipher.final()]).toString('utf8');
  } catch {
    return '';
  }
}

function pinVersionForHash(pinHash) {
  return crypto.createHash('sha256').update(String(pinHash || '')).digest('hex').slice(0, 16);
}

function createCustomerPinSessionToken(phone, pinHash) {
  const payload = {
    type: 'customer_pin',
    phone: String(phone),
    v: pinVersionForHash(pinHash),
    iat: Date.now(),
    exp: Date.now() + 90 * 24 * 60 * 60 * 1000,
  };
  const payloadB64 = Buffer.from(JSON.stringify(payload)).toString('base64url');
  const signature = crypto.createHmac('sha256', getTokenSecret()).update(payloadB64).digest('base64url');
  return `pinsess.${payloadB64}.${signature}`;
}

// ----------------------------------------------------------------------------
// DELIVERY CODE (4 digits, shown only to the customer) + RIDER AUTH HELPERS
// ----------------------------------------------------------------------------
const DELIVERY_CODE_MAX_FAILS = 4; // wrong tries before a lock

async function reserveDeliveryCodeAttempt(orderFilter, nowMs) {
  return Order.findOneAndUpdate(
    {
      $and: [
        orderFilter,
        { deliveryCodeBlocked: { $ne: true } },
        { deliveryCodeFails: { $lt: DELIVERY_CODE_MAX_FAILS } },
        { $or: [
          { deliveryCodeLockedUntil: { $exists: false } },
          { deliveryCodeLockedUntil: null },
          { deliveryCodeLockedUntil: { $lte: new Date(nowMs) } },
        ] },
      ],
    },
    { $inc: { deliveryCodeFails: 1, deliveryCodeTotalFails: 1 } },
    { returnDocument: 'after' }
  ).select('deliveryCodeFails deliveryCodeTotalFails').lean();
}
const DELIVERY_CODE_LOCK_MS = 15 * 60 * 1000; // 15 minutes
const DELIVERY_CODE_HARD_BLOCK_FAILS = 12; // total wrong tries -> only shopkeeper can complete the order
const RIDER_SESSION_MS = 90 * 24 * 60 * 60 * 1000;

function generateDeliveryCode() {
  return String(crypto.randomInt(0, 10000)).padStart(4, '0');
}

function normalizeDeliveryCode(raw) {
  if (typeof raw !== 'string' && typeof raw !== 'number') return '';
  const digits = String(raw).replace(/\D/g, '');
  return /^\d{4}$/.test(digits) ? digits : '';
}

function riderVersionForHash(passwordHash) {
  return crypto.createHash('sha256').update(`rider:${String(passwordHash || '')}`).digest('hex').slice(0, 16);
}

function createRiderToken(rider) {
  const payload = {
    type: 'rider',
    riderId: String(rider._id),
    shopId: rider.shopId ? String(rider.shopId) : '',
    villageId: rider.villageId ? String(rider.villageId) : '',
    isPoolRider: Boolean(rider.isPoolRider),
    v: riderVersionForHash(rider.passwordHash),
    iat: Date.now(),
    exp: Date.now() + RIDER_SESSION_MS,
  };
  const payloadB64 = Buffer.from(JSON.stringify(payload)).toString('base64url');
  const signature = crypto.createHmac('sha256', getTokenSecret()).update(`rider.${payloadB64}`).digest('base64url');
  return `rider.${payloadB64}.${signature}`;
}

function verifyRiderToken(token) {
  if (!token || typeof token !== 'string') return null;
  const parts = token.split('.');
  if (parts.length !== 3 || parts[0] !== 'rider') return null;
  const [, payloadB64, sig] = parts;
  const expected = crypto.createHmac('sha256', getTokenSecret()).update(`rider.${payloadB64}`).digest('base64url');
  const a = Buffer.from(sig);
  const b = Buffer.from(expected);
  if (a.length !== b.length || !crypto.timingSafeEqual(a, b)) return null;
  try {
    const payload = JSON.parse(Buffer.from(payloadB64, 'base64url').toString('utf8'));
    if (payload.type !== 'rider' || !payload.exp || Date.now() > payload.exp) return null;
    if (!mongoose.Types.ObjectId.isValid(payload.riderId)) return null;
    if (!payload.isPoolRider && payload.shopId && !mongoose.Types.ObjectId.isValid(payload.shopId)) return null;
    return payload;
  } catch {
    return null;
  }
}

function cleanRiderUsernameDisplay(raw) {
  if (typeof raw !== 'string') return '';
  const display = raw.trim();
  return /^[A-Za-z0-9._]{4,20}$/.test(display) ? display : '';
}

function normalizeRiderUsername(raw) {
  const display = cleanRiderUsernameDisplay(raw);
  return display ? display.toLowerCase() : '';
}

function validateRiderPassword(raw) {
  return typeof raw === 'string' && raw.length >= 6 && raw.length <= 64;
}

function verifyCustomerPinSessionToken(token) {
  if (!token || typeof token !== 'string') return null;
  const parts = token.split('.');
  if (parts.length !== 3 || parts[0] !== 'pinsess') return null;
  const [, payloadB64, sig] = parts;
  const expectedSig = crypto.createHmac('sha256', getTokenSecret()).update(payloadB64).digest('base64url');
  const sigBuf = Buffer.from(sig);
  const expectedBuf = Buffer.from(expectedSig);
  if (sigBuf.length !== expectedBuf.length || !crypto.timingSafeEqual(sigBuf, expectedBuf)) return null;
  try {
    const payload = JSON.parse(Buffer.from(payloadB64, 'base64url').toString('utf8'));
    if (payload.type !== 'customer_pin') return null;
    if (!payload.exp || Date.now() > payload.exp) return null;
    if (!normalizeIndianPhone(payload.phone)) return null;
    if (!payload.v) return null;
    return { phone: payload.phone, v: payload.v };
  } catch {
    return null;
  }
}

const GOOGLE_WEB_CLIENT_ID = String(process.env.GOOGLE_WEB_CLIENT_ID || '635477919114-gg70nvjh5okalcsmuspd6uo1c4qiemhg.apps.googleusercontent.com').trim();
const CUSTOMER_SESSION_IDLE_TTL_MS = 30 * 24 * 60 * 60 * 1000;
const CUSTOMER_SESSION_ABSOLUTE_TTL_MS = 180 * 24 * 60 * 60 * 1000;

function createCustomerSessionToken(account, deviceKey = '', priorPayload = null) {
  const now = Date.now();
  const validPriorIssue = Number.isFinite(Number(priorPayload?.iat)) && Number(priorPayload.iat) <= now;
  const iat = validPriorIssue ? Number(priorPayload.iat) : now;
  const priorAbsolute = Number(priorPayload?.absoluteExp ?? priorPayload?.exp);
  const absoluteExp = Number.isFinite(priorAbsolute) && priorAbsolute > now
    ? Math.min(priorAbsolute, iat + CUSTOMER_SESSION_ABSOLUTE_TTL_MS)
    : iat + CUSTOMER_SESSION_ABSOLUTE_TTL_MS;
  const exp = Math.min(now + CUSTOMER_SESSION_IDLE_TTL_MS, absoluteExp);
  const payload = {
    type: 'customer_session', phone: account.phone, sub: account.googleSub || '',
    device: deviceKey || account.primaryDeviceKey || '', sv: Number(account.sessionVersion || 0),
    iat, exp, absoluteExp,
  };
  const data = Buffer.from(JSON.stringify(payload)).toString('base64url');
  return `custsess.${data}.${crypto.createHmac('sha256', getTokenSecret()).update(data).digest('base64url')}`;
}

function parseCustomerSessionToken(req) {
  const raw = String(req.headers['x-customer-session'] || req.body?.customerSession || '').trim();
  const parts = raw.split('.');
  if (parts.length !== 3 || parts[0] !== 'custsess') return null;
  const expected = crypto.createHmac('sha256', getTokenSecret()).update(parts[1]).digest();
  const actual = Buffer.from(parts[2]);
  const expectedText = Buffer.from(expected.toString('base64url'));
  if (actual.length !== expectedText.length || !crypto.timingSafeEqual(actual, expectedText)) return null;
  try {
    const payload = JSON.parse(Buffer.from(parts[1], 'base64url').toString('utf8'));
    const now = Date.now();
    if (payload.type !== 'customer_session' || !normalizeIndianPhone(payload.phone)) return null;
    if (!Number.isFinite(Number(payload.exp)) || now > Number(payload.exp)) return null;
    if (payload.absoluteExp && (!Number.isFinite(Number(payload.absoluteExp)) || now > Number(payload.absoluteExp))) return null;
    if (payload.absoluteExp && Number(payload.exp) > Number(payload.absoluteExp)) return null;
    if (payload.device && !/^[a-f0-9]{64}$/.test(payload.device)) return null;
    return payload;
  } catch { return null; }
}

async function getVerifiedCustomerSession(req) {
  try {
    const payload = parseCustomerSessionToken(req);
    if (!payload) return null;
    const account = await CustomerAccount.findOne({ phone: payload.phone }).select('phone secondaryPhone googleSub passwordHash sessionVersion customerName googleName googleEmail mobileChangeUsed mobileChangeRequest savedAddresses').lean();
    if (!account || Number(account.sessionVersion || 0) !== Number(payload.sv || 0)) return null;
    if (payload.sub && account.googleSub !== payload.sub) return null;
    if (!payload.sub && !account.passwordHash) return null;
    return { phone: account.phone, sub: payload.sub || '', deviceKey: payload.device || '', payload, account, allowedPhones: [account.phone, account.secondaryPhone].filter(Boolean) };
  } catch { return null; }
}

async function bindCustomerPhoneToDevice(deviceKey, phone, googleSub = '') {
  const key = typeof deviceKey === 'string' ? deviceKey.trim().toLowerCase() : '';
  if (!/^[a-f0-9]{64}$/.test(key)) return { ok: false, code: 'DEVICE_KEY_REQUIRED' };
  let doc = await DeviceBinding.findOne({ deviceKey: key }).select('phones googleSubs').lean();
  if (!doc) {
    try {
      await DeviceBinding.create({ deviceKey: key, phones: [phone], googleSubs: googleSub ? [googleSub] : [], lastSeenAt: new Date() });
      return { ok: true };
    } catch (err) {
      if (!err || err.code !== 11000) throw err;
      doc = await DeviceBinding.findOne({ deviceKey: key }).select('phones googleSubs').lean();
    }
  }
  const phones = Array.isArray(doc?.phones) ? doc.phones : [];
  if (!phones.includes(phone) && phones.length >= 2) return { ok: false, code: 'DEVICE_PHONE_LIMIT', message: 'इस डिवाइस से पहले ही 2 मोबाइल नंबर जोड़े जा चुके हैं।' };
  const sizeFilter = phones.includes(phone) ? {} : { $expr: { $lt: [{ $size: { $ifNull: ['$phones', []] } }, 2] } };
  const updated = await DeviceBinding.updateOne({ deviceKey: key, ...sizeFilter }, {
    $addToSet: { phones: phone, ...(googleSub ? { googleSubs: googleSub } : {}) },
    $set: { lastSeenAt: new Date() },
  });
  if (updated.modifiedCount || updated.matchedCount) return { ok: true };
  const latest = await DeviceBinding.findOne({ deviceKey: key }).select('phones').lean();
  if (latest?.phones?.includes(phone)) return { ok: true };
  return { ok: false, code: 'DEVICE_PHONE_LIMIT', message: 'इस डिवाइस से अधिकतम 2 मोबाइल नंबर ही जोड़े जा सकते हैं।' };
}

let _googleSigningKeyCache = { keys: [], expiresAt: 0 };
function fetchGoogleSigningKeys(forceRefresh = false) {
  if (!forceRefresh && _googleSigningKeyCache.expiresAt > Date.now() && _googleSigningKeyCache.keys.length) return Promise.resolve(_googleSigningKeyCache.keys);
  return new Promise((resolve, reject) => {
    const request = https.get('https://www.googleapis.com/oauth2/v3/certs', { timeout: 8000, headers: { Accept: 'application/json' } }, (response) => {
      let raw = '';
      response.setEncoding('utf8');
      response.on('data', (chunk) => { raw += chunk; if (raw.length > 200000) request.destroy(new Error('Google key set too large')); });
      response.on('end', () => {
        try {
          if (response.statusCode !== 200) throw new Error('Google signing keys unavailable');
          const parsed = JSON.parse(raw);
          const keys = Array.isArray(parsed.keys) ? parsed.keys.filter((k) => k.kty === 'RSA' && k.use === 'sig' && k.alg === 'RS256' && k.kid) : [];
          if (!keys.length) throw new Error('No Google RSA signing keys');
          const cacheHeader = String(response.headers['cache-control'] || '');
          const maxAge = Number((cacheHeader.match(/max-age=(\d+)/i) || [])[1] || 300);
          _googleSigningKeyCache = { keys, expiresAt: Date.now() + Math.max(60, Math.min(maxAge, 86400)) * 1000 };
          resolve(keys);
        } catch (err) { reject(err); }
      });
    });
    request.on('timeout', () => request.destroy(new Error('Google signing key request timed out')));
    request.on('error', reject);
  });
}

async function verifyGoogleIdToken(idToken, expectedNonce = '') {
  if (typeof idToken !== 'string' || idToken.length < 100 || idToken.length > 12000) return null;
  const parts = idToken.split('.');
  if (parts.length !== 3) return null;
  let header, payload, signature;
  try {
    header = JSON.parse(Buffer.from(parts[0], 'base64url').toString('utf8'));
    payload = JSON.parse(Buffer.from(parts[1], 'base64url').toString('utf8'));
    signature = Buffer.from(parts[2], 'base64url');
  } catch { return null; }
  const now = Math.floor(Date.now() / 1000);
  const audiences = Array.isArray(payload.aud) ? payload.aud : [payload.aud];
  if (!expectedNonce || header.alg !== 'RS256' || !header.kid || !audiences.includes(GOOGLE_WEB_CLIENT_ID) || !['accounts.google.com', 'https://accounts.google.com'].includes(payload.iss) || !payload.sub || !Number.isFinite(Number(payload.exp)) || Number(payload.exp) <= now || (payload.iat && Number(payload.iat) > now + 90) || (expectedNonce && String(payload.nonce || '') !== String(expectedNonce))) return null;
  if (!(payload.email_verified === true || payload.email_verified === 'true')) return null;
  try {
    let keys = await fetchGoogleSigningKeys(false);
    let jwk = keys.find((k) => k.kid === header.kid);
    if (!jwk) { keys = await fetchGoogleSigningKeys(true); jwk = keys.find((k) => k.kid === header.kid); }
    if (!jwk) return null;
    const publicKey = crypto.createPublicKey({ key: jwk, format: 'jwk' });
    const signedData = Buffer.from(`${parts[0]}.${parts[1]}`);
    if (!crypto.verify('RSA-SHA256', signedData, publicKey, signature)) return null;
  } catch (err) {
    console.error('Google ID token signature verification failed:', err.message);
    return null;
  }
  return { sub: String(payload.sub), email: String(payload.email || '').toLowerCase(), name: String(payload.name || '').slice(0, 100), picture: String(payload.picture || '').slice(0, 600) };
}

function hashCustomerPassword(password) { return hashCustomerPin(password); }
function verifyCustomerPassword(password, hash) { return verifyCustomerPin(password, hash); }
function normalizeCustomerDeviceKey(value) { return typeof value === 'string' && /^[a-f0-9]{64}$/i.test(value.trim()) ? value.trim().toLowerCase() : ''; }

function parseCustomerPinSessionToken(req) {
  const candidates = [];
  const pushVal = (raw) => {
    if (!raw || typeof raw !== 'string') return;
    for (const part of raw.split(',')) {
      const clean = part.trim();
      if (clean.startsWith('pinsess.')) candidates.push(clean);
    }
  };
  pushVal(req.headers['x-customer-pin-token']);
  pushVal(req.headers['x-order-token']);
  if (req.query && typeof req.query.pinToken === 'string') pushVal(req.query.pinToken);
  if (req.body && typeof req.body.pinToken === 'string') pushVal(req.body.pinToken);
  if (req.body && typeof req.body.customerPinToken === 'string') pushVal(req.body.customerPinToken);
  for (const cand of candidates) {
    const parsed = verifyCustomerPinSessionToken(cand);
    if (parsed) return parsed;
  }
  return null;
}

async function getVerifiedPinSessionPhone(req) {
  try {
    const customerSession = await getVerifiedCustomerSession(req);
    if (customerSession) return customerSession.phone;
    const parsed = parseCustomerPinSessionToken(req);
    if (!parsed) return '';
    const account = await CustomerAccount.findOne({ phone: parsed.phone }).select('pinHash').lean();
    if (!account || !account.pinHash) return '';
    if (pinVersionForHash(account.pinHash) !== parsed.v) return '';
    return parsed.phone;
  } catch {
    return '';
  }
}

async function recordPinFailure(account) {
  const now = new Date();
  const updated = await CustomerAccount.findOneAndUpdate({ _id: account._id }, [
    { $set: { failedAttempts: { $cond: [ { $and: [ { $ne: ['$lockedUntil', null] }, { $lte: ['$lockedUntil', now] } ] }, 1, { $add: [ { $ifNull: ['$failedAttempts', 0] }, 1 ] } ] } } },
    { $set: { lockedUntil: { $cond: [ { $gte: ['$failedAttempts', 5] }, new Date(now.getTime() + 15 * 60 * 1000), null ] } } }
  ], { returnDocument: 'after' }).lean();
  return { attempts: updated.failedAttempts, lockedUntil: updated.lockedUntil };
}

async function restoreSingleStockEntry({ id, vid = '', qty = 0 }) {
  if (!id || !qty || qty <= 0) return false;
  if (vid) {
    const doc = await MenuItem.findById(id).lean();
    if (!doc || !Array.isArray(doc.variants) || doc.variants.length === 0) return false;
    let touched = false;
    const nextVars = doc.variants.map((v) => {
      if (String(v.vid) !== String(vid)) return v;
      if (v.stockCount === null || v.stockCount === undefined) return v;
      touched = true;
      const nextCount = Math.max(0, Number(v.stockCount || 0) + qty);
      return {
        ...v,
        stockCount: nextCount,
        inStock: Number(v.stockCount || 0) === 0 ? true : v.inStock !== false,
      };
    });
    if (!touched) return false;
    const anyVariantInStock = nextVars.some((v) => v.inStock !== false && (v.stockCount === null || v.stockCount === undefined || v.stockCount > 0));
    await MenuItem.updateOne(
      { _id: id },
      { $set: { variants: nextVars, inStock: anyVariantInStock ? true : doc.inStock } }
    );
    return true;
  }
  await MenuItem.updateOne(
    { _id: id, stockCount: { $ne: null } },
    [
      {
        $set: {
          stockCount: { $add: ['$stockCount', qty] },
          inStock: { $cond: [{ $eq: ['$stockCount', 0] }, true, '$inStock'] },
        },
      },
    ]
  );
  return true;
}

async function restoreMenuStockSafely(items) {
  let changed = false;
  for (const it of items || []) {
    if (it.menuItemId && it.quantity > 0) {
      const did = await restoreSingleStockEntry({
        id: it.menuItemId,
        vid: it.variantId || '',
        qty: it.quantity,
      });
      if (did) changed = true;
    }
  }
  if (changed) invalidatePublicReadCache();
}

// ----------------------------------------------------------------------------
// CLOUDINARY SIGNED UPLOAD & ORPHAN IMAGE CLEANUP (Zero-Dependency via crypto)
// ----------------------------------------------------------------------------

const mediaSignRateMap = new Map();

function getCloudinaryConfig() {
  let cloudName = String(process.env.CLOUDINARY_CLOUD_NAME || '').trim();
  let apiKey = String(process.env.CLOUDINARY_API_KEY || '').trim();
  let apiSecret = String(process.env.CLOUDINARY_API_SECRET || '').trim();

  if ((!cloudName || !apiKey || !apiSecret) && process.env.CLOUDINARY_URL) {
    try {
      const parsed = new URL(String(process.env.CLOUDINARY_URL).trim());
      if (parsed.protocol === 'cloudinary:') {
        cloudName = cloudName || decodeURIComponent(parsed.hostname || '');
        apiKey = apiKey || decodeURIComponent(parsed.username || '');
        apiSecret = apiSecret || decodeURIComponent(parsed.password || '');
      }
    } catch (_) {}
  }

  if (!cloudName || !apiKey || !apiSecret) {
    return { configured: false, cloudName: '', apiKey: '', apiSecret: '' };
  }
  return { configured: true, cloudName, apiKey, apiSecret };
}

function signCloudinaryParams(params, apiSecret) {
  const keys = Object.keys(params)
    .filter((k) => {
      if (k === 'file' || k === 'cloud_name' || k === 'resource_type' || k === 'api_key') return false;
      const v = params[k];
      return v !== undefined && v !== null && String(v) !== '';
    })
    .sort();
  const payload = keys.map((k) => `${k}=${params[k]}`).join('&') + apiSecret;
  return crypto.createHash('sha1').update(payload, 'utf8').digest('hex');
}

function escapeRegExpStr(str) {
  return String(str || '').replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

function extractOwnedCloudinaryPublicIds(rawImageUrl, cloudName, shopId) {
  if (!rawImageUrl || !cloudName || !shopId) return [];
  const prefix = `gaonrasoi/shops/${String(shopId)}/`;
  const parts = String(rawImageUrl)
    .split(/\s+\+\s+|\s*\|\s*|,(?=\s*https?:\/\/)|\s+(?=https?:\/\/)/i)
    .map((s) => s.trim())
    .filter(Boolean);

  const ids = new Set();
  for (const part of parts) {
    try {
      const u = new URL(part);
      if (u.hostname.toLowerCase() !== 'res.cloudinary.com') continue;
      const marker = `/${cloudName}/image/upload/`;
      const idx = u.pathname.indexOf(marker);
      if (idx === -1) continue;
      let rest = decodeURIComponent(u.pathname.slice(idx + marker.length));
      const folderIdx = rest.indexOf('gaonrasoi/');
      if (folderIdx === -1) continue;
      rest = rest.slice(folderIdx);
      rest = rest.replace(/\.[a-zA-Z0-9]{2,5}$/, '');
      if (rest.startsWith(prefix) && rest.length > prefix.length) {
        ids.add(rest);
      }
    } catch (_) {}
  }
  return Array.from(ids);
}

async function destroyCloudinaryPublicId(publicId, cfg) {
  if (!cfg || !cfg.configured || !publicId) return false;
  try {
    const timestamp = Math.floor(Date.now() / 1000);
    const signature = signCloudinaryParams({ invalidate: 'true', public_id: publicId, timestamp }, cfg.apiSecret);
    const body = new URLSearchParams({
      public_id: publicId,
      timestamp: String(timestamp),
      api_key: cfg.apiKey,
      signature,
      invalidate: 'true',
    });
    const res = await fetch(`https://api.cloudinary.com/v1_1/${encodeURIComponent(cfg.cloudName)}/image/destroy`, {
      method: 'POST',
      headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
      body: body.toString(),
    });
    return res.ok;
  } catch (err) {
    console.warn('Cloudinary destroy skipped:', err?.message || err);
    return false;
  }
}

async function cleanupUnusedCloudinaryImages(rawImageUrl, shopId) {
  const cfg = getCloudinaryConfig();
  if (!cfg.configured) return;
  const publicIds = extractOwnedCloudinaryPublicIds(rawImageUrl, cfg.cloudName, shopId);
  for (const publicId of publicIds) {
    try {
      const rx = { $regex: escapeRegExpStr(publicId) };
      const [stillInMenu, stillInBanner] = await Promise.all([
        MenuItem.exists({ $or: [{ imageUrl: rx }, { 'variants.imageUrl': rx }] }),
        Shop.exists({ shopBannerUrl: rx }),
      ]);
      if (!stillInMenu && !stillInBanner) {
        await destroyCloudinaryPublicId(publicId, cfg);
      }
    } catch (_) {}
  }
}

function checkMediaSignRateLimit(shopId) {
  const key = String(shopId || 'default');
  const now = Date.now();
  const windowMs = 10 * 60 * 1000;
  const maxRequests = 25;
  let arr = mediaSignRateMap.get(key) || [];
  arr = arr.filter((ts) => now - ts < windowMs);
  if (arr.length >= maxRequests) {
    mediaSignRateMap.set(key, arr);
    return false;
  }
  arr.push(now);
  mediaSignRateMap.set(key, arr);
  if (mediaSignRateMap.size > 500) {
    for (const [k, v] of mediaSignRateMap.entries()) {
      if (!v.length || now - v[v.length - 1] >= windowMs) mediaSignRateMap.delete(k);
    }
  }
  return true;
}

function sanitizeMenuImageUrl(raw) {
  const val = String(raw || '').trim();
  if (!val) return { ok: true, value: '' };
  if (val.length > 1800) {
    return { ok: false, error: 'Image URL is too long (max 1800 chars).' };
  }
  const parts = val
    .split(/\s+\+\s+|\s*\|\s*|,(?=\s*https?:\/\/)|\s+(?=https?:\/\/)/i)
    .map((s) => s.trim())
    .filter(Boolean);
  if (parts.length === 0 || parts.length > 4) {
    return { ok: false, error: 'Provide up to 4 valid image URLs.' };
  }
  for (const part of parts) {
    if (!/^https?:\/\/\S+$/i.test(part) && !/^(\.?\/)?images\/[a-zA-Z0-9._\-\/]+$/i.test(part)) {
      return { ok: false, error: 'Only valid http(s) image URLs are allowed (base64/data URIs are not permitted).' };
    }
  }
  return { ok: true, value: parts.join(' + ') };
}

let _cachedDefaultShopId = null;
let _cachedDefaultVillageId = null;

function sanitizeOrderFeeBands(rawBands) {
  if (rawBands === undefined || rawBands === null) return { ok: true, bands: [] };
  if (!Array.isArray(rawBands) || rawBands.length > 20) {
    return { ok: false, error: 'अधिकतम 20 ऑर्डर-फीस स्लैब सेट किए जा सकते हैं।' };
  }
  const bands = [];
  for (const row of rawBands) {
    const rawUpTo = row && row.upToAmount;
    const rawFee = row && row.feeAmount;
    if (rawUpTo === '' || rawUpTo === null || rawUpTo === undefined || rawFee === '' || rawFee === null || rawFee === undefined) {
      return { ok: false, error: 'हर फीस स्लैब में ऑर्डर सीमा और वॉलेट फीस दोनों भरें।' };
    }
    const upToAmount = Number(rawUpTo);
    const feeAmount = Number(rawFee);
    if (!Number.isFinite(upToAmount) || !Number.isFinite(feeAmount) || upToAmount < 0 || feeAmount < 0) {
      return { ok: false, error: 'स्लैब की राशि और फीस 0 या उससे अधिक वैध संख्या होनी चाहिए।' };
    }
    bands.push({ upToAmount: Math.round(upToAmount), feeAmount: Math.round(feeAmount) });
  }
  bands.sort((a, b) => a.upToAmount - b.upToAmount);
  for (let i = 1; i < bands.length; i += 1) {
    if (bands[i].upToAmount <= bands[i - 1].upToAmount) {
      return { ok: false, error: 'हर स्लैब की “तक” राशि अलग और बढ़ते क्रम में होनी चाहिए।' };
    }
  }
  return { ok: true, bands };
}

function calculateShopOrderPlatformFee(shop, discountedSubtotal) {
  const amount = Math.max(0, Number(discountedSubtotal) || 0);
  const bands = Array.isArray(shop?.orderFeeBands) ? shop.orderFeeBands : [];
  const orderedBands = bands
    .filter((band) => Number.isFinite(Number(band?.upToAmount)) && Number.isFinite(Number(band?.feeAmount)))
    .sort((a, b) => Number(a.upToAmount) - Number(b.upToAmount));
  if (bands.length > 0) {
    const matchingBand = orderedBands.find((band) => Number(band.upToAmount) >= amount);
    const selectedBand = matchingBand || orderedBands[orderedBands.length - 1];
    return Math.max(0, Math.round(Number(selectedBand?.feeAmount) || 0));
  }
  return Math.max(0, Math.round(Number(shop?.platformFeePerOrder) || 0));
}

function isShopWalletPaused(shop) {
  if (!shop) return false;
  const flatFee = Number(shop.platformFeePerOrder || 0);
  const hasTierFee = Array.isArray(shop.orderFeeBands) && shop.orderFeeBands.some((band) => Number(band?.feeAmount || 0) > 0);
  if (flatFee <= 0 && !hasTierFee) return false;
  const minLim = Number.isFinite(Number(shop.walletMinLimit)) ? Number(shop.walletMinLimit) : 0;
  return Number(shop.walletBalance || 0) <= minLim;
}

async function getBrandConfig() {
  if (_cachedBrandConfig) return _cachedBrandConfig;
  let doc = await StoreSettings.findOne({ key: 'default' })
    .select(
      'brandNameHi brandNameEn brandTaglineHi brandTaglineEn billingBands gstEnabled distanceDeliveryEnabled roadFactor basePetrolPrice currentPetrolPrice bikeMileageKmPerL rainNightSurgeEnabled rainNightSurgeAmount distanceSlabs festivalTheme festivalStartAt festivalEndAt festivalBannerText festivalCouponCode'
    )
    .lean()
    .catch(() => null);
  const cfg = {
    brandNameHi: (doc && String(doc.brandNameHi || '').trim()) || 'हाटलो',
    brandNameEn: (doc && String(doc.brandNameEn || '').trim()) || 'HaatLo',
    brandTaglineHi: (doc && String(doc.brandTaglineHi || '').trim()) || 'आपके शहर की हर दुकान, एक ही जगह!',
    brandTaglineEn: (doc && String(doc.brandTaglineEn || '').trim()) || 'Every local shop in your town, in one app!',
    billingBands: Array.isArray(doc?.billingBands) ? doc.billingBands : [],
    gstEnabled: doc?.gstEnabled === true,
    distanceDeliveryEnabled: doc?.distanceDeliveryEnabled === true,
    roadFactor: doc?.roadFactor ?? null,
    basePetrolPrice: doc?.basePetrolPrice ?? null,
    currentPetrolPrice: doc?.currentPetrolPrice ?? null,
    bikeMileageKmPerL: doc?.bikeMileageKmPerL ?? null,
    rainNightSurgeEnabled: doc?.rainNightSurgeEnabled === true,
    rainNightSurgeAmount: doc?.rainNightSurgeAmount ?? null,
    distanceSlabs: Array.isArray(doc?.distanceSlabs) ? doc.distanceSlabs : [],
    festivalTheme: (doc && String(doc.festivalTheme || '').trim()) || 'off',
    festivalStartAt: doc?.festivalStartAt ?? null,
    festivalEndAt: doc?.festivalEndAt ?? null,
    festivalBannerText: (doc && String(doc.festivalBannerText || '').trim()) || '',
    festivalCouponCode: (doc && String(doc.festivalCouponCode || '').trim()) || '',
  };
  _cachedBrandConfig = cfg;
  return cfg;
}

function mapShopToStoreSettings(shop, village = null, brand = null) {
  const b = brand || _cachedBrandConfig || {
    brandNameHi: 'हाटलो',
    brandNameEn: 'HaatLo',
    brandTaglineHi: 'आपके शहर की हर दुकान, एक ही जगह!',
    brandTaglineEn: 'Every local shop in your town, in one app!',
    billingBands: [],
    gstEnabled: false,
    distanceDeliveryEnabled: false, roadFactor: null, basePetrolPrice: null, currentPetrolPrice: null, bikeMileageKmPerL: null,
    rainNightSurgeEnabled: false, rainNightSurgeAmount: null, distanceSlabs: [],
    festivalTheme: 'off', festivalStartAt: null, festivalEndAt: null, festivalBannerText: '', festivalCouponCode: '',
  };
  if (!shop) {
    return {
      brandNameHi: b.brandNameHi,
      brandNameEn: b.brandNameEn,
      brandTaglineHi: b.brandTaglineHi,
      brandTaglineEn: b.brandTaglineEn,
      shopId: '',
      shopSlug: '',
      shopType: 'FOOD_BAKERY',
      shopBannerUrl: '',
      villageId: '',
      villageNameHi: '',
      villageNameEn: '',
      shopNameHi: b.brandNameHi,
      shopNameEn: b.brandNameEn,
      taglineHi: b.brandTaglineHi,
      taglineEn: b.brandTaglineEn,
      isOpen: true,
      isApproved: true,
      isWalletPaused: false,
      isAcceptingOrders: true,
      platformFeePerOrder: 0,
      deliveryCharge: 0,
      freeDeliveryAbove: 0,
      minOrderAmount: 0,
      packagingCharge: 0, handlingFee: 0, smallCartFee: 0, smallCartThreshold: 0,
      customerPlatformFee: 0, customerPlatformFeeMrp: 0, billingBands: getEffectiveBillingBands(null, b), gstEnabled: b.gstEnabled === true,
      ...getEffectiveDistanceConfig(null, b),
      lat: null, lng: null,
      useCustomCustomerBilling: false, useCustomDistanceDelivery: false,
      useCustomBillingBands: false, customDeliveryFee: 0, customPlatformFee: 0,
      deliveryRadiusKm: null,
      openHoursHi: 'सुबह 9:00 बजे से रात 9:30 बजे तक',
      openHoursEn: '9:00 AM – 9:30 PM',
      deliveryEtaText: '20–35 min',
      supportPhone: '',
      upiId: '',
      fssaiNumber: '',
      drugLicenseNumber: '',
      announcementHi: '',
      announcementEn: '',
      timerTitleHi: '',
      timerTitleEn: '',
      timerEndsAt: null,
      festivalTheme: b.festivalTheme || 'off',
      festivalStartAt: b.festivalStartAt || null,
      festivalEndAt: b.festivalEndAt || null,
      festivalBannerText: b.festivalBannerText || '',
      festivalCouponCode: b.festivalCouponCode || '',
    };
  }
  const walletPaused = isShopWalletPaused(shop);
  const approved = shop.isApproved !== false;
  const open = Boolean(shop.isOpen);
  const sType = normalizeShopType(shop.shopType);
  const packCharge = 0;
  const effHandling = 0;
  const effSmallCartFee = 0;
  const effSmallCartBelow = 0;
  return {
    brandNameHi: b.brandNameHi,
    brandNameEn: b.brandNameEn,
    brandTaglineHi: b.brandTaglineHi,
    brandTaglineEn: b.brandTaglineEn,
    shopId: String(shop._id),
    shopSlug: shop.slug || '',
    shopType: sType,
    shopBannerUrl: shop.shopBannerUrl || '',
    villageId: shop.villageId ? String(shop.villageId._id || shop.villageId) : '',
    villageNameHi: (village && village.nameHi) || (shop.villageId && shop.villageId.nameHi) || '',
    villageNameEn: (village && village.nameEn) || (shop.villageId && shop.villageId.nameEn) || '',
    shopNameHi: shop.nameHi || b.brandNameHi,
    shopNameEn: shop.nameEn || b.brandNameEn,
    taglineHi: shop.taglineHi || '',
    taglineEn: shop.taglineEn || '',
    isOpen: open && approved && !walletPaused,
    rawIsOpen: open,
    isApproved: approved,
    isWalletPaused: walletPaused,
    isAcceptingOrders: open && approved && !walletPaused,
    platformFeePerOrder: Number(shop.platformFeePerOrder || 0),
    deliveryCharge: 0, freeDeliveryAbove: 0, minOrderAmount: Math.max(0, Number(shop.minOrderAmount || 0)),
    packagingCharge: packCharge, handlingFee: effHandling, smallCartFee: effSmallCartFee, smallCartThreshold: effSmallCartBelow,
    customerPlatformFee: 0, customerPlatformFeeMrp: 0, gstEnabled: b.gstEnabled === true,
    ...getEffectiveDistanceConfig(shop, b),
    lat: shop.lat !== null && shop.lat !== undefined && Number.isFinite(Number(shop.lat)) ? Number(shop.lat) : null, lng: shop.lng !== null && shop.lng !== undefined && Number.isFinite(Number(shop.lng)) ? Number(shop.lng) : null,
    billingBands: getEffectiveBillingBands(shop, b),
    useCustomCustomerBilling: Boolean(shop.useCustomCustomerBilling),
    useCustomDistanceDelivery: Boolean(shop.useCustomDistanceDelivery),
    useCustomBillingBands: Boolean(shop.useCustomBillingBands),
    customDeliveryFee: Math.max(0, Number(shop.customDeliveryFee || 0)),
    customPlatformFee: Math.max(0, Number(shop.customPlatformFee || 0)),
    deliveryRadiusKm: shop.deliveryRadiusKm ?? null,
    openHoursHi: shop.openHoursHi || '',
    openHoursEn: shop.openHoursEn || '',
    deliveryEtaText: shop.deliveryEtaText || '20–35 min',
    supportPhone: shop.supportPhone || '',
    upiId: shop.upiId || '',
    fssaiNumber: shop.fssaiNumber || '',
    drugLicenseNumber: shop.drugLicenseNumber || '',
    announcementHi: shop.announcementHi || '',
    announcementEn: shop.announcementEn || '',
    timerTitleHi: shop.timerTitleHi || '',
    timerTitleEn: shop.timerTitleEn || '',
    timerEndsAt: shop.timerEndsAt || null,
    festivalTheme: b.festivalTheme || 'off',
    festivalStartAt: b.festivalStartAt || null,
    festivalEndAt: b.festivalEndAt || null,
    festivalBannerText: b.festivalBannerText || '',
    festivalCouponCode: b.festivalCouponCode || '',
  };
}

async function getDefaultShop() {
  if (_cachedDefaultShopId) {
    const cached = await Shop.findById(_cachedDefaultShopId).populate('villageId').lean();
    if (cached) return cached;
    _cachedDefaultShopId = null;
  }
  let shop = await Shop.findOne({ isDefault: true }).populate('villageId').lean();
  if (!shop) {
    shop = await Shop.findOne({}).sort({ createdAt: 1 }).populate('villageId').lean();
  }
  if (shop) {
    _cachedDefaultShopId = shop._id;
    if (shop.villageId && shop.villageId._id) _cachedDefaultVillageId = shop.villageId._id;
  }
  return shop;
}

async function resolvePublicShop({ shopId, shopSlug } = {}) {
  const explicitShopId = shopId !== undefined && shopId !== null && String(shopId).trim() !== '';
  const explicitShopSlug = shopSlug !== undefined && shopSlug !== null && String(shopSlug).trim() !== '';
  if (explicitShopId) {
    const id = String(shopId).trim();
    if (!mongoose.Types.ObjectId.isValid(id)) return null;
    return Shop.findById(id).populate('villageId').lean();
  }
  if (explicitShopSlug) {
    if (typeof shopSlug !== 'string') return null;
    return Shop.findOne({ slug: shopSlug.trim().toLowerCase() }).populate('villageId').lean();
  }
  // Only requests without an explicit shop selector may use the default-shop safeguard.
  const def = await getDefaultShop();
  if (def) {
    const defCount = await MenuItem.countDocuments({ shopId: def._id, inStock: { $ne: false } });
    if (defCount > 2) return def;
    const richerShops = await Shop.find({ isApproved: true, isOpen: true, _id: { $ne: def._id } })
      .populate('villageId')
      .lean();
    for (const cand of richerShops) {
      if (!isShopWalletPaused(cand)) {
        const cCount = await MenuItem.countDocuments({ shopId: cand._id, inStock: { $ne: false } });
        if (cCount > defCount && cCount >= 5) return cand;
      }
    }
  }
  return def;
}

async function requireAdmin(req, res, next) {
  if (!process.env.ADMIN_PASSWORD) {
    return res.status(503).json({ error: 'ADMIN_PASSWORD is not configured on server.' });
  }
  const authHeader = req.headers.authorization || '';
  const token = authHeader.startsWith('Bearer ') ? authHeader.slice(7).trim() : '';
  const payload = verifyAdminToken(token);
  if (!payload) {
    return res.status(401).json({ error: 'Unauthorized: Invalid or expired session.' });
  }
  req.admin = payload;
  try {
    if (payload.role === 'VENDOR') {
      const vendorShop = await Shop.findById(payload.shopId).populate('villageId').lean();
      if (!vendorShop) {
        return res.status(401).json({ error: 'Shop account not found.' });
      }
      if (!vendorShop.isApproved) {
        return res.status(403).json({ error: 'Your shop account is currently suspended by Super Admin.' });
      }
      if (!payload.vendorSessionId || payload.vendorSessionId !== vendorShop.activeVendorSessionId) {
        return res.status(401).json({ code: 'VENDOR_SESSION_REPLACED', error: 'इस वेंडर अकाउंट में दूसरे डिवाइस से लॉगिन हुआ है। सुरक्षा के लिए इस डिवाइस से लॉगआउट किया गया।' });
      }
      req.scopedShopId = vendorShop._id;
      req.scopedShop = vendorShop;
    } else {
      const requestedId = String(req.headers['x-shop-id'] || req.query.shopId || '').trim();
      let shop = null;
      if (requestedId && mongoose.Types.ObjectId.isValid(requestedId)) {
        shop = await Shop.findById(requestedId).populate('villageId').lean();
      }
      if (!shop) shop = await getDefaultShop();
      if (!shop) {
        return res.status(503).json({ error: 'No shop initialized in database yet.' });
      }
      req.scopedShopId = shop._id;
      req.scopedShop = shop;
    }
    next();
  } catch (err) {
    console.error('requireAdmin scope error:', err);
    return res.status(500).json({ error: 'Failed to resolve shop session.' });
  }
}

function requireSuperAdmin(req, res, next) {
  requireAdmin(req, res, () => {
    if (!req.admin || req.admin.role !== 'SUPER_ADMIN') {
      return res.status(403).json({ error: 'Forbidden: Super Admin access required.' });
    }
    next();
  });
}

function validateObjectId(req, res, next) {
  if (!mongoose.Types.ObjectId.isValid(req.params.id)) {
    return res.status(400).json({ error: 'Invalid resource ID.' });
  }
  next();
}

async function requireRider(req, res, next) {
  try {
    const authHeader = req.headers.authorization || '';
    const token = authHeader.startsWith('Bearer ') ? authHeader.slice(7).trim() : '';
    const payload = verifyRiderToken(token);
    if (!payload) {
      return res.status(401).json({ code: 'RIDER_AUTH', error: 'Session expired. Please log in again.' });
    }
    const rider = await Rider.findById(payload.riderId).select('+passwordHash').lean();
    if (!rider || !rider.username || !rider.passwordHash || riderVersionForHash(rider.passwordHash) !== payload.v) {
      return res.status(401).json({ code: 'RIDER_AUTH', error: 'Session expired. Please log in again.' });
    }
    if (rider.isActive === false) {
      return res.status(403).json({ code: 'RIDER_DISABLED', error: 'Your rider account is turned off.' });
    }
    if (rider.isPoolRider || !rider.shopId) {
      const brand = await getBrandConfig();
      let villageDoc = null;
      if (rider.villageId) {
        villageDoc = await Village.findById(rider.villageId).select('nameHi nameEn isActive').lean();
      }
      req.rider = rider;
      req.riderShop = {
        nameHi: villageDoc ? `${brand.brandNameHi} • ${villageDoc.nameHi}` : `${brand.brandNameHi} साझा पूल`,
        nameEn: villageDoc ? `${brand.brandNameEn} • ${villageDoc.nameEn}` : `${brand.brandNameEn} Pool`,
        isPool: true,
      };
    } else {
      const shop = await Shop.findById(rider.shopId).select('nameHi nameEn isApproved').lean();
      if (!shop || !shop.isApproved) {
        return res.status(403).json({ code: 'RIDER_DISABLED', error: 'This shop is currently suspended.' });
      }
      req.rider = rider;
      req.riderShop = shop;
    }
    delete rider.passwordHash;
    next();
  } catch (err) {
    console.error('requireRider error:', err);
    res.status(500).json({ error: 'Failed to verify rider session.' });
  }
}

// ----------------------------------------------------------------------------
// ----------------------------------------------------------------------------
// 2. MONGOOSE SCHEMAS & MODELS (MULTI-VILLAGE / ALL-IN-ONE BAZAAR / PREPAID WALLET)
// ----------------------------------------------------------------------------

const SHOP_TYPE_ENUM = [
  'FOOD_BAKERY',
  'KIRANA',
  'SWEETS_DAIRY',
  'VEG_FRUITS',
  'CLOTHING',
  'FOOTWEAR',
  'ELECTRONICS',
  'MEDICAL',
  'STATIONERY',
  'GENERAL',
  // Legacy aliases accepted seamlessly
  'GROCERY_KIRANA',
  'CLOTHING_FASHION',
  'ELECTRONICS_MOBILE',
  'MEDICAL_HEALTH',
  'STATIONERY_GIFT',
  'GENERAL_HOME',
];

const SHOP_TYPE_ALIASES = {
  GROCERY_KIRANA: 'KIRANA',
  CLOTHING_FASHION: 'CLOTHING',
  ELECTRONICS_MOBILE: 'ELECTRONICS',
  MEDICAL_HEALTH: 'MEDICAL',
  STATIONERY_GIFT: 'STATIONERY',
  GENERAL_HOME: 'GENERAL',
};

const DIET_TYPE_ENUM = ['VEG', 'NON_VEG', 'EGG', 'NA'];

function normalizeShopType(raw) {
  const clean = String(raw || '').trim().toUpperCase();
  const mapped = SHOP_TYPE_ALIASES[clean] || clean;
  return SHOP_TYPE_ENUM.includes(mapped) ? mapped : 'FOOD_BAKERY';
}

const MAIN_CATEGORY_KEYS = [
  'KIRANA',
  'FOOD_BAKERY',
  'SWEETS_DAIRY',
  'VEG_FRUITS',
  'CLOTHING',
  'FOOTWEAR',
  'ELECTRONICS',
  'MEDICAL',
  'STATIONERY',
  'GENERAL',
];

const LEGACY_CATEGORY_TO_MAIN = {
  // Food & Bakery legacy sub-categories
  SNACKS: 'FOOD_BAKERY',
  'FAST FOOD': 'FOOD_BAKERY',
  CHINESE: 'FOOD_BAKERY',
  MEALS: 'FOOD_BAKERY',
  COMBOS: 'FOOD_BAKERY',
  'COLD DRINKS': 'FOOD_BAKERY',
  BEVERAGES: 'FOOD_BAKERY',
  BAKERY: 'FOOD_BAKERY',
  PIZZA: 'FOOD_BAKERY',
  BURGER: 'FOOD_BAKERY',
  MOMOS: 'FOOD_BAKERY',
  FOOD_BAKERY: 'FOOD_BAKERY',
  // Kirana & Grocery legacy sub-categories
  GROCERY_KIRANA: 'KIRANA',
  KIRANA: 'KIRANA',
  'ATTA RICE DAL': 'KIRANA',
  'OIL GHEE MASALA': 'KIRANA',
  'BISCUITS NAMKEEN': 'KIRANA',
  'DAILY NEEDS': 'KIRANA',
  'SOAP DETERGENT': 'KIRANA',
  'TEA COFFEE SUGAR': 'KIRANA',
  GROCERY: 'KIRANA',
  // Sweets & Dairy
  SWEETS_DAIRY: 'SWEETS_DAIRY',
  SWEETS: 'SWEETS_DAIRY',
  DAIRY: 'SWEETS_DAIRY',
  MITHAI: 'SWEETS_DAIRY',
  'SWEETS & DAIRY': 'SWEETS_DAIRY',
  'ICE CREAM': 'SWEETS_DAIRY',
  // Veg & Fruits
  VEG_FRUITS: 'VEG_FRUITS',
  VEGETABLES: 'VEG_FRUITS',
  FRUITS: 'VEG_FRUITS',
  'VEG & FRUITS': 'VEG_FRUITS',
  SABZI: 'VEG_FRUITS',
  // Clothing
  CLOTHING_FASHION: 'CLOTHING',
  CLOTHING: 'CLOTHING',
  'MENS WEAR': 'CLOTHING',
  'WOMENS WEAR': 'CLOTHING',
  'KIDS WEAR': 'CLOTHING',
  INNERWEAR: 'CLOTHING',
  SAREE: 'CLOTHING',
  FASHION: 'CLOTHING',
  // Footwear
  FOOTWEAR: 'FOOTWEAR',
  SHOES: 'FOOTWEAR',
  SLIPPERS: 'FOOTWEAR',
  SANDALS: 'FOOTWEAR',
  // Electronics & Mobile
  ELECTRONICS_MOBILE: 'ELECTRONICS',
  ELECTRONICS: 'ELECTRONICS',
  'MOBILE ACCESSORIES': 'ELECTRONICS',
  CHARGERS: 'ELECTRONICS',
  EARPHONES: 'ELECTRONICS',
  ELECTRICAL: 'ELECTRONICS',
  // Medical
  MEDICAL_HEALTH: 'MEDICAL',
  MEDICAL: 'MEDICAL',
  MEDICINES: 'MEDICAL',
  HEALTHCARE: 'MEDICAL',
  WELLNESS: 'MEDICAL',
  // Stationery
  STATIONERY_GIFT: 'STATIONERY',
  STATIONERY: 'STATIONERY',
  BOOKS: 'STATIONERY',
  GIFTS: 'STATIONERY',
  TOYS: 'STATIONERY',
  // General
  GENERAL_HOME: 'GENERAL',
  GENERAL: 'GENERAL',
  'HOME & KITCHEN': 'GENERAL',
  COSMETICS: 'GENERAL',
  PLASTICWARE: 'GENERAL',
  HARDWARE: 'GENERAL',
  OTHER: 'GENERAL',
};

function normalizeMainCategory(rawCat, shopType = '') {
  const fallback = shopType ? normalizeShopType(shopType) : 'FOOD_BAKERY';
  const clean = String(rawCat || '')
    .trim()
    .replace(/\s+/g, ' ')
    .toUpperCase();
  if (!clean) return fallback;
  if (LEGACY_CATEGORY_TO_MAIN[clean]) return LEGACY_CATEGORY_TO_MAIN[clean];
  if (MAIN_CATEGORY_KEYS.includes(clean)) return clean;
  // Heuristic substring fallback so any custom legacy string maps cleanly to one of the 10 main categories
  if (/KIRANA|ATTA|RICE|DAL|GROCER|MASALA|NAMKEEN|OIL|GHEE|SUGAR/.test(clean)) return 'KIRANA';
  if (/SWEET|MITHAI|DAIRY|PANEER|MILK|CURD|LASSI|RABRI|ICE CREAM/.test(clean)) return 'SWEETS_DAIRY';
  if (/VEG|FRUIT|SABZI|SABJI/.test(clean)) return 'VEG_FRUITS';
  if (/CLOTH|SHIRT|JEANS|KURTI|SAREE|WEAR|FASHION/.test(clean)) return 'CLOTHING';
  if (/SHOE|SLIPPER|CHAPPAL|SANDAL|FOOT/.test(clean)) return 'FOOTWEAR';
  if (/MOBILE|CHARGER|CABLE|EARPHONE|ELECTR|BULB/.test(clean)) return 'ELECTRONICS';
  if (/MEDIC|PHARMA|HEALTH|TABLET|SYRUP/.test(clean)) return 'MEDICAL';
  if (/STATIONER|NOTEBOOK|PEN|PENCIL|BOOK|GIFT|TOY/.test(clean)) return 'STATIONERY';
  if (/SNACK|FOOD|CHINESE|MEAL|COMBO|DRINK|BEVERAGE|BURGER|PIZZA|SAMOSA|CHAAT|BAKERY/.test(clean)) return 'FOOD_BAKERY';
  return fallback;
}

const PURE_STAPLE_VEG_RE =
  /\b(rice|chawal|basmati|atta|aata|wheat|gehu|gehun|maida|suji|sooji|besan|poha|daliya|dal|daal|toor|arhar|moong|masoor|chana|rajma|sugar|cheeni|chini|jaggery|gur|salt|namak|turmeric|haldi|mirch|dhaniya|jeera|mustard oil|refined oil|soyabean oil|ghee|milk|doodh|paneer|curd|dahi|tea|chai|coffee|potato|aloo|onion|pyaz|tomato|tamatar)\b|(चावल|बासमती|आटा|गेहूँ|गेहूं|मैदा|सूजी|बेसन|पोहा|दलिया|दाल|चीनी|गुड़|नमक|हल्दी|मिर्च|धनिया|जीरा|तेल|घी|दूध|पनीर|दही|आलू|प्याज|टमाटर)/i;
const GENUINE_NON_VEG_RE =
  /\b(chicken|mutton|fish|prawn|meat|murga|gosht|keema|biryani.*chicken|egg|anda|omelette)\b|(चिकन|मटन|मछली|गोश्त|मुर्गा|कीमा|अंडा|अंडे|ऑमलेट)/i;

function normalizePublicItemDiet(item, mainCat, shopType = '') {
  const effShopType = shopType ? normalizeShopType(shopType) : mainCat;
  const nonFoodShop = !['FOOD_BAKERY', 'SWEETS_DAIRY', 'KIRANA', 'VEG_FRUITS'].includes(effShopType) &&
    !['FOOD_BAKERY', 'SWEETS_DAIRY', 'KIRANA', 'VEG_FRUITS'].includes(mainCat);
  if (nonFoodShop) {
    return { dietType: 'NA', isVeg: true };
  }
  const combinedName = `${item.nameHi || ''} ${item.nameEn || ''}`;
  let dt = String(item.dietType || '').toUpperCase();
  if (!DIET_TYPE_ENUM.includes(dt)) {
    dt = item.isVeg === false ? 'NON_VEG' : effShopType === 'FOOD_BAKERY' || effShopType === 'SWEETS_DAIRY' ? 'VEG' : 'NA';
  }
  // Auto-heal accidental NON_VEG flag on pure vegetarian staples (e.g. चावल / Rice / Atta / Dal in Kirana shops)
  if ((dt === 'NON_VEG' || item.isVeg === false) && PURE_STAPLE_VEG_RE.test(combinedName) && !GENUINE_NON_VEG_RE.test(combinedName)) {
    dt = mainCat === 'KIRANA' || mainCat === 'VEG_FRUITS' ? 'VEG' : 'VEG';
  }
  return {
    dietType: dt,
    isVeg: dt !== 'NON_VEG' && dt !== 'EGG',
  };
}

function defaultDietTypeForShop(shopType) {
  const st = normalizeShopType(shopType);
  return st === 'FOOD_BAKERY' || st === 'SWEETS_DAIRY' ? 'VEG' : 'NA';
}

const villageSchema = new mongoose.Schema(
  {
    nameHi: { type: String, required: true, trim: true, maxlength: 80 },
    nameEn: { type: String, required: true, trim: true, maxlength: 80 },
    slug: { type: String, required: true, unique: true, lowercase: true, trim: true },
    district: { type: String, default: '', trim: true, maxlength: 80 },
    pincode: { type: String, default: '', trim: true, maxlength: 12 },
    centerLat: { type: Number, default: null, min: -90, max: 90 },
    centerLng: { type: Number, default: null, min: -180, max: 180 },
    serviceRadiusKm: { type: Number, default: 4, min: 0.5 },
    isActive: { type: Boolean, default: true },
    sortOrder: { type: Number, default: 0 },
  },
  { timestamps: true }
);

const shopSchema = new mongoose.Schema(
  {
    villageId: { type: mongoose.Schema.Types.ObjectId, ref: 'Village', required: true, index: true },
    shopType: { type: String, enum: SHOP_TYPE_ENUM, default: 'FOOD_BAKERY', index: true },
    nameHi: { type: String, required: true, trim: true, maxlength: 100 },
    nameEn: { type: String, required: true, trim: true, maxlength: 100 },
    slug: { type: String, required: true, unique: true, lowercase: true, trim: true },
    shopBannerUrl: { type: String, default: '', trim: true, maxlength: 600 },
    taglineHi: { type: String, default: '', trim: true, maxlength: 140 },
    taglineEn: { type: String, default: '', trim: true, maxlength: 140 },
    lat: { type: Number, default: null, min: -90, max: 90 },
    lng: { type: Number, default: null, min: -180, max: 180 },
    gpsAccuracy: { type: Number, default: null },
    gpsSource: { type: String, enum: ['MANUAL', 'LIVE_LOCK', null], default: null },
    ownerName: { type: String, default: '', trim: true, maxlength: 80 },
    ownerPhone: { type: String, required: true, unique: true, trim: true },
    passwordHash: { type: String, required: true },
    activeVendorSessionId: { type: String, default: '' },
    isDefault: { type: Boolean, default: false },
    isApproved: { type: Boolean, default: true },
    isOpen: { type: Boolean, default: true },
    deliveryCharge: { type: Number, default: 0, min: 0 },
    freeDeliveryAbove: { type: Number, default: 0, min: 0 },
    minOrderAmount: { type: Number, default: 0, min: 0 },
    packagingCharge: { type: Number, default: null, min: 0 },
    handlingFee: { type: Number, default: null, min: 0 },
    smallCartFee: { type: Number, default: null, min: 0 },
    smallCartThreshold: { type: Number, default: null, min: 0 },
    deliveryRadiusKm: { type: Number, default: null, min: 0 },
    deliveryEtaText: { type: String, default: '20–35 min', trim: true, maxlength: 40 },
    openHoursHi: { type: String, default: 'सुबह 9:00 बजे से रात 9:30 बजे तक', trim: true },
    openHoursEn: { type: String, default: '9:00 AM – 9:30 PM', trim: true },
    supportPhone: { type: String, default: '', trim: true },
    upiId: { type: String, default: '', trim: true },
    fssaiNumber: { type: String, default: '', trim: true, maxlength: 30 },
    drugLicenseNumber: { type: String, default: '', trim: true, maxlength: 40 },
    announcementHi: { type: String, default: '', trim: true },
    announcementEn: { type: String, default: '', trim: true },
    timerTitleHi: { type: String, default: '', trim: true },
    timerTitleEn: { type: String, default: '', trim: true },
    timerEndsAt: { type: Date, default: null },
    // Platform Fee & Prepaid Vendor Wallet. orderFeeBands use discounted item subtotal thresholds;
    // platformFeePerOrder remains the legacy fallback if no tier matches.
    platformFeePerOrder: { type: Number, default: 5, min: 0 },
    useCustomCustomerBilling: { type: Boolean, default: false },
    useCustomDistanceDelivery: { type: Boolean, default: false },
    customDistanceDelivery: { type: mongoose.Schema.Types.Mixed, default: null },
    useCustomBillingBands: { type: Boolean, default: false },
    customBillingBands: { type: [mongoose.Schema.Types.Mixed], default: [] },
    customDeliveryFee: { type: Number, default: 0, min: 0 },
    customPlatformFee: { type: Number, default: 0, min: 0 },
    orderFeeBands: {
      type: [{ upToAmount: { type: Number, min: 0 }, feeAmount: { type: Number, min: 0 } }],
      default: [],
    },
    walletBalance: { type: Number, default: 0 },
    walletMinLimit: { type: Number, default: 0 },
    totalOrdersDelivered: { type: Number, default: 0, min: 0 },
    totalPlatformFeesPaid: { type: Number, default: 0, min: 0 },
    totalAdFeesPaid: { type: Number, default: 0, min: 0 },
  },
  { timestamps: true }
);

const walletTransactionSchema = new mongoose.Schema(
  {
    shopId: { type: mongoose.Schema.Types.ObjectId, ref: 'Shop', required: true, index: true },
    type: { type: String, enum: ['RECHARGE', 'ORDER_FEE', 'FEE_REFUND', 'ADJUSTMENT', 'AD_FEE'], required: true },
    amount: { type: Number, required: true }, // + for credit, - for debit
    balanceAfter: { type: Number, required: true },
    orderId: { type: mongoose.Schema.Types.ObjectId, ref: 'Order', default: null, index: true },
    adCampaignId: { type: mongoose.Schema.Types.ObjectId, ref: 'AdCampaign', default: null, index: true },
    orderNumber: { type: String, default: '', trim: true },
    utrReference: { type: String, default: '', trim: true, maxlength: 80 },
    note: { type: String, default: '', trim: true, maxlength: 200 },
    createdBy: { type: String, default: 'SYSTEM', trim: true },
  },
  { timestamps: true }
);

const productVariantSchema = new mongoose.Schema(
  {
    vid: { type: String, required: true, trim: true, maxlength: 40 },
    labelHi: { type: String, required: true, trim: true, maxlength: 80 },
    labelEn: { type: String, default: '', trim: true, maxlength: 80 },
    size: { type: String, default: '', trim: true, maxlength: 40 },
    color: { type: String, default: '', trim: true, maxlength: 40 },
    colorHex: { type: String, default: '', trim: true, maxlength: 16 },
    sellingPrice: { type: Number, required: true, min: 0 },
    mrpPrice: { type: Number, default: 0, min: 0 },
    makingCost: { type: Number, default: 0, min: 0 },
    inStock: { type: Boolean, default: true },
    stockCount: { type: Number, default: null, min: 0 },
    imageUrl: { type: String, default: '', trim: true, maxlength: 600 },
  },
  { _id: false }
);

const menuItemSchema = new mongoose.Schema(
  {
    shopId: { type: mongoose.Schema.Types.ObjectId, ref: 'Shop', index: true, default: null },
    nameHi: { type: String, required: true, trim: true },
    nameEn: { type: String, required: true, trim: true },
    descHi: { type: String, default: '', trim: true },
    descEn: { type: String, default: '', trim: true },
    category: { type: String, default: 'Snacks', trim: true },
    unitText: { type: String, default: '', trim: true, maxlength: 40 },
    warrantyText: { type: String, default: '', trim: true, maxlength: 60 },
    mrpPrice: { type: Number, default: 0, min: 0 },
    mrpMode: { type: String, enum: ['MRP', 'NO_MRP', null], default: null },
    sellingPrice: { type: Number, required: true, min: 0 },
    makingCost: { type: Number, required: true, min: 0 },
    imageUrl: { type: String, default: '', trim: true },
    inStock: { type: Boolean, default: true },
    stockCount: { type: Number, default: null, min: 0 }, // null = unlimited, integer = auto-decrement
    isVeg: { type: Boolean, default: true },
    dietType: { type: String, enum: DIET_TYPE_ENUM, default: 'VEG' },
    variants: { type: [productVariantSchema], default: [] },
    isPopular: { type: Boolean, default: false },
    sortOrder: { type: Number, default: 0 },
  },
  { timestamps: true }
);

const orderItemSchema = new mongoose.Schema(
  {
    menuItemId: { type: mongoose.Schema.Types.ObjectId, ref: 'MenuItem', required: true },
    variantId: { type: String, default: '', trim: true, maxlength: 40 },
    variantLabelHi: { type: String, default: '', trim: true, maxlength: 90 },
    variantLabelEn: { type: String, default: '', trim: true, maxlength: 90 },
    unitText: { type: String, default: '', trim: true, maxlength: 40 },
    nameHi: { type: String, required: true },
    nameEn: { type: String, required: true },
    category: { type: String, default: '', trim: true },
    quantity: { type: Number, required: true, min: 1 },
    sellingPrice: { type: Number, required: true, min: 0 },
    mrpPrice: { type: Number, default: 0, min: 0 },
    mrpMode: { type: String, enum: ['MRP', 'NO_MRP', null], default: null },
    makingCost: { type: Number, required: true, min: 0 },
  },
  { _id: false }
);

const orderSchema = new mongoose.Schema(
  {
    orderNumber: { type: String, required: true, unique: true },
    shopId: { type: mongoose.Schema.Types.ObjectId, ref: 'Shop', index: true, default: null },
    shopType: { type: String, enum: SHOP_TYPE_ENUM, default: 'FOOD_BAKERY', index: true },
    readyForPickupAt: { type: Date, default: null, index: true },
    villageId: { type: mongoose.Schema.Types.ObjectId, ref: 'Village', index: true, default: null },
    shopNameHi: { type: String, default: '' },
    shopNameEn: { type: String, default: '' },
    villageNameHi: { type: String, default: '' },
    villageNameEn: { type: String, default: '' },
    // Snapshot the chosen area label/radius and calculated distance at order time;
    // do not copy the village-center coordinates into every order record.
    deliveryAreaSnapshot: {
      villageId: { type: mongoose.Schema.Types.ObjectId, ref: 'Village', default: null },
      nameHi: { type: String, default: '' },
      nameEn: { type: String, default: '' },
      serviceRadiusKm: { type: Number, default: null },
      distanceMeters: { type: Number, default: null, min: 0 },
      distanceType: { type: String, enum: ['STRAIGHT_LINE'], default: 'STRAIGHT_LINE' },
    },
    platformFee: { type: Number, default: 0, min: 0 },
    platformFeeDeducted: { type: Boolean, default: false },
    customerName: { type: String, required: true, trim: true, maxlength: 100 },
    phone: { type: String, required: true, match: /^[6-9]\d{9}$/ },
    address: { type: String, required: true, trim: true, maxlength: 300 },
    customerNote: { type: String, default: '', trim: true, maxlength: 200 },
    gpsLocation: {
      lat: { type: Number, default: null },
      lng: { type: Number, default: null },
      mapLink: { type: String, default: '' },
      accuracy: { type: Number, default: null },
      pinAdjusted: { type: Boolean, default: false },
    },
    items: { type: [orderItemSchema], required: true, validate: (v) => v.length > 0 },
    subtotal: { type: Number, required: true, min: 0 },
    discountAmount: { type: Number, default: 0, min: 0 },
    couponCode: { type: String, default: '', trim: true },
    freeDeliveryWaived: { type: Boolean, default: false },
    packagingCharge: { type: Number, default: 0, min: 0 },
    handlingFee: { type: Number, default: 0, min: 0 },
    smallCartFee: { type: Number, default: 0, min: 0 },
    customerPlatformFee: { type: Number, default: 0, min: 0 },
    customerPlatformFeeMrp: { type: Number, default: 0, min: 0 },
    deliveryCharge: { type: Number, required: true, min: 0 },
    baseDeliveryCharge: { type: Number, default: 0, min: 0 },
    distanceKm: { type: Number, default: null, min: 0 },
    fuelSurcharge: { type: Number, default: 0, min: 0 },
    surgeAmount: { type: Number, default: 0, min: 0 },
    riderPayout: { type: Number, default: null, min: 0 },
    riderTip: { type: Number, default: 0, min: 0, max: 500 },
    totalAmount: { type: Number, required: true, min: 0 },
    billingBandId: { type: String, default: '' },
    feeBreakdown: { type: [mongoose.Schema.Types.Mixed], default: [] },
    totalMakingCost: { type: Number, required: true, min: 0 },
    paymentMethod: { type: String, enum: ['COD'], default: 'COD' },
    paymentCollectedMode: { type: String, enum: ['Pending', 'Cash', 'UPI'], default: 'Pending' },
    assignedRider: {
      riderId: { type: mongoose.Schema.Types.ObjectId, ref: 'Rider', default: null },
      name: { type: String, default: '' },
      phone: { type: String, default: '' },
    },
    riderCashSettled: { type: Boolean, default: false },
    // 4-digit delivery code: shown only to the customer; rider must enter it to mark Delivered.
    deliveryCodeEnc: { type: String, default: '', select: false },
    deliveryCodeRequired: { type: Boolean, default: false },
    riderPoolBroadcastAt: { type: Date, default: null },
    deliveryCodeFails: { type: Number, default: 0 },
    deliveryCodeTotalFails: { type: Number, default: 0 },
    deliveryCodeLockedUntil: { type: Date, default: null },
    deliveryCodeBlocked: { type: Boolean, default: false },
    deliveredVia: { type: String, enum: ['', 'RiderCode', 'Rider', 'Shop'], default: '' },
    deliveredAtReal: { type: Date, default: null },
    source: { type: String, enum: ['Website', 'Phone'], default: 'Website' },
    adminNote: { type: String, default: '', trim: true, maxlength: 250 },
    cancelDeadlineAt: { type: Date, default: null },
    cancelledBy: { type: String, enum: ['', 'Customer', 'Admin'], default: '' },
    cancelledAt: { type: Date, default: null },
    hiddenByCustomer: { type: Boolean, default: false },
    customerHiddenAt: { type: Date, default: null },
    customerIssueReport: {
      reported: { type: Boolean, default: false },
      reason: { type: String, default: '', trim: true, maxlength: 240 },
      reportedAt: { type: Date, default: null },
    },
    // 4-Lock Anti-Cheat Unreachable / Fake-Customer Dispute System (protects both Vendor ₹5 fee & Platform revenue)
    unreachableDispute: {
      status: { type: String, enum: ['NONE', 'ALERTED', 'REFUNDED', 'PENDING_SUPER', 'CUSTOMER_DENIED'], default: 'NONE' },
      reportedByRole: { type: String, enum: ['', 'RIDER', 'VENDOR'], default: '' },
      reportedAt: { type: Date, default: null },
      riderGpsLat: { type: Number, default: null },
      riderGpsLng: { type: Number, default: null },
      distanceFromCustomerM: { type: Number, default: null },
      reason: { type: String, default: '', trim: true, maxlength: 200 },
      customerRespondedAt: { type: Date, default: null },
      customerResponse: { type: String, enum: ['', 'WANT_ORDER', 'ALREADY_RECEIVED'], default: '' },
      resolvedAt: { type: Date, default: null },
    },
    isFirstTimeCustomer: { type: Boolean, default: false },
    accessToken: { type: String, default: '' },
    clientOrderId: { type: String, default: undefined, index: { unique: true, sparse: true } },
    stockRestored: { type: Boolean, default: false },
    status: {
      type: String,
      enum: ['Pending', 'Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery', 'Delivered', 'Cancelled'],
      default: 'Pending',
    },
    statusSchedule: {
      cookingAt: { type: Date, default: null },
      outForDeliveryAt: { type: Date, default: null },
      deliveredAt: { type: Date, default: null },
      etaEndsAt: { type: Date, default: null },
      noteHi: { type: String, default: '', trim: true, maxlength: 140 },
      noteEn: { type: String, default: '', trim: true, maxlength: 140 },
      updatedAt: { type: Date, default: null },
    },
  },
  { timestamps: true }
);

const storeSettingsSchema = new mongoose.Schema(
  {
    key: { type: String, default: 'default', unique: true },
    // Super Admin 1-Click Dynamic Platform Branding (Default: HaatLo / हाटलो — editable anytime without code deploy!)
    brandNameHi: { type: String, default: 'हाटलो', trim: true, maxlength: 60 },
    brandNameEn: { type: String, default: 'HaatLo', trim: true, maxlength: 60 },
    brandTaglineHi: { type: String, default: 'आपके शहर की हर दुकान, एक ही जगह!', trim: true, maxlength: 140 },
    brandTaglineEn: { type: String, default: 'Every local shop in your town, in one app!', trim: true, maxlength: 140 },
    // Explicitly empty until Super Admin configures fee bands.
    billingBands: { type: [mongoose.Schema.Types.Mixed], default: [] },
    gstEnabled: { type: Boolean, default: false },
    distanceDeliveryEnabled: { type: Boolean, default: false },
    roadFactor: { type: Number, default: null, min: 1, max: 3 },
    basePetrolPrice: { type: Number, default: null, min: 0 },
    currentPetrolPrice: { type: Number, default: null, min: 0 },
    bikeMileageKmPerL: { type: Number, default: null, min: 1 },
    rainNightSurgeEnabled: { type: Boolean, default: false },
    rainNightSurgeAmount: { type: Number, default: null, min: 0 },
    distanceSlabs: { type: [mongoose.Schema.Types.Mixed], default: [] },
    adBannerHeight: { type: Number, default: 130, min: 60, max: 400 },
    adSlideSeconds: { type: Number, default: 5, min: 2, max: 30 },
    shopNameHi: { type: String, default: 'हाटलो' },
    shopNameEn: { type: String, default: 'HaatLo' },
    isOpen: { type: Boolean, default: true },
    deliveryCharge: { type: Number, default: 0, min: 0 },
    freeDeliveryAbove: { type: Number, default: 0, min: 0 },
    minOrderAmount: { type: Number, default: 0, min: 0 },
    deliveryRadiusKm: { type: Number, default: null, min: 0 },
    openHoursHi: { type: String, default: 'सुबह 9:00 बजे से रात 9:30 बजे तक' },
    openHoursEn: { type: String, default: '9:00 AM – 9:30 PM' },
    supportPhone: { type: String, default: '', trim: true },
    upiId: { type: String, default: '', trim: true },
    announcementHi: { type: String, default: '', trim: true },
    announcementEn: { type: String, default: '', trim: true },
    timerTitleHi: { type: String, default: '', trim: true },
    timerTitleEn: { type: String, default: '', trim: true },
    timerEndsAt: { type: Date, default: null },
    // 🎉 Festival / Special Day Engine (Super Admin 1-click themes)
    festivalTheme: { type: String, default: 'off', trim: true, maxlength: 20 },
    festivalStartAt: { type: Date, default: null },
    festivalEndAt: { type: Date, default: null },
    festivalBannerText: { type: String, default: '', trim: true, maxlength: 200 },
    festivalCouponCode: { type: String, default: '', trim: true, maxlength: 20 },
    // Auto-generated persistent VAPID keys for 100% Free Lock-Screen Web Push Notifications (zero env setup required)
    vapidPublicKey: { type: String, default: '', trim: true },
    vapidPrivateKeyEnc: { type: String, default: '', trim: true },
  },
  { timestamps: true }
);

const pushSubscriptionSchema = new mongoose.Schema(
  {
    endpoint: { type: String, required: true, unique: true, trim: true, maxlength: 1000 },
    keys: {
      p256dh: { type: String, required: true, trim: true },
      auth: { type: String, required: true, trim: true },
    },
    role: { type: String, enum: ['CUSTOMER', 'VENDOR', 'SUPER_ADMIN', 'RIDER'], default: 'CUSTOMER', index: true },
    shopId: { type: mongoose.Schema.Types.ObjectId, ref: 'Shop', default: null, index: true },
    villageId: { type: mongoose.Schema.Types.ObjectId, ref: 'Village', default: null, index: true },
    riderId: { type: mongoose.Schema.Types.ObjectId, ref: 'Rider', default: null, index: true },
    vendorSessionId: { type: String, default: '' },
    phone: { type: String, default: '', index: true },
    userAgent: { type: String, default: '', maxlength: 250 },
    lastActiveAt: { type: Date, default: Date.now },
  },
  { timestamps: true }
);

const customerNoticeSchema = new mongoose.Schema(
  {
    shopId: { type: mongoose.Schema.Types.ObjectId, ref: 'Shop', default: null, index: true }, // null = Super Admin Global Notice for all shops/villages
    senderRole: { type: String, enum: ['SUPER_ADMIN', 'VENDOR'], default: 'VENDOR' },
    shopNameHi: { type: String, default: '', trim: true, maxlength: 80 },
    shopNameEn: { type: String, default: '', trim: true, maxlength: 80 },
    title: { type: String, required: true, trim: true, maxlength: 100 },
    body: { type: String, required: true, trim: true, maxlength: 260 },
    couponCode: { type: String, default: '', uppercase: true, trim: true, maxlength: 24 },
    isActive: { type: Boolean, default: true, index: true },
    expiresAt: { type: Date, default: () => new Date(Date.now() + 7 * 24 * 60 * 60 * 1000) },
  },
  { timestamps: true }
);

const blockedNumberSchema = new mongoose.Schema(
  {
    shopId: { type: mongoose.Schema.Types.ObjectId, ref: 'Shop', index: true, default: null }, // null = Global block
    phone: { type: String, required: true, match: /^[6-9]\d{9}$/ },
    reason: { type: String, default: 'Blocked by Admin', trim: true },
    blockedAt: { type: Date, default: Date.now },
    expiresAt: { type: Date, default: null }, // null = permanent, Date = auto-unblocks after timestamp
  },
  { timestamps: true }
);

const couponSchema = new mongoose.Schema(
  {
    shopId: { type: mongoose.Schema.Types.ObjectId, ref: 'Shop', index: true, default: null },
    code: { type: String, required: true, uppercase: true, trim: true },
    titleHi: { type: String, default: '', trim: true, maxlength: 80 },
    titleEn: { type: String, default: '', trim: true, maxlength: 80 },
    applyTarget: { type: String, enum: ['ITEMS', 'FREE_DELIVERY', 'BOTH'], default: 'ITEMS' },
    discountType: { type: String, enum: ['FLAT', 'PERCENT', 'FREE_DELIVERY'], required: true },
    discountValue: { type: Number, default: 0, min: 0 },
    minOrderAmount: { type: Number, default: 0, min: 0 },
    maxDiscount: { type: Number, default: 0, min: 0 },
    freeDeliveryIncluded: { type: Boolean, default: false },
    applicableCategories: [{ type: String, trim: true }],
    applicableItemIds: [{ type: mongoose.Schema.Types.ObjectId, ref: 'MenuItem' }],
    usageLimit: { type: Number, default: 0, min: 0 },
    perUserLimit: { type: Number, default: 0, min: 0 },
    firstOrderOnly: { type: Boolean, default: false },
    showOnStorefront: { type: Boolean, default: true },
    expiresAt: { type: Date, default: null },
    isActive: { type: Boolean, default: true },
    usedCount: { type: Number, default: 0, min: 0 },
  },
  { timestamps: true }
);

const expenseSchema = new mongoose.Schema(
  {
    shopId: { type: mongoose.Schema.Types.ObjectId, ref: 'Shop', index: true, default: null },
    title: { type: String, required: true, trim: true, maxlength: 120 },
    category: {
      type: String,
      enum: ['Gas/Fuel', 'Ingredients', 'Packaging', 'Delivery/Petrol', 'Staff', 'Other'],
      default: 'Other',
    },
    amount: { type: Number, required: true, min: 0 },
    note: { type: String, default: '', trim: true, maxlength: 200 },
    expenseDate: { type: Date, default: Date.now },
  },
  { timestamps: true }
);

const riderSchema = new mongoose.Schema(
  {
    shopId: { type: mongoose.Schema.Types.ObjectId, ref: 'Shop', index: true, default: null }, // null when isPoolRider = true
    villageId: { type: mongoose.Schema.Types.ObjectId, ref: 'Village', index: true, default: null }, // Zone/Town for Shared Pool Riders
    isPoolRider: { type: Boolean, default: false, index: true }, // Shared Central Rider Pool (zero fixed salary burden on shopkeepers!)
    name: { type: String, required: true, trim: true, maxlength: 80 },
    phone: { type: String, required: true, match: /^[6-9]\d{9}$/ },
    vehicleNote: { type: String, default: 'Bike', trim: true, maxlength: 60 },
    isActive: { type: Boolean, default: true },
    // Rider app login (set by shopkeeper or Super Admin). passwordHash is never returned unless explicitly selected.
    // username is the lowercase login key; usernameDisplay preserves exactly how
    // Super Admin/shopkeeper entered it for human-readable admin lists.
    username: { type: String, lowercase: true, trim: true, default: undefined, match: /^[a-z0-9._]{4,20}$/ },
    usernameDisplay: { type: String, trim: true, default: undefined, match: /^[A-Za-z0-9._]{4,20}$/ },
    passwordHash: { type: String, default: '', select: false },
    lastLoginAt: { type: Date, default: null },
    // Persistent Online/Offline switch: once a rider switches Online ON, they stay Online until they
    // explicitly switch Offline or Logout (even if they close the website/app or browse Instagram!).
    isOnline: { type: Boolean, default: false },
    lastSeenAt: { type: Date, default: null },
    onlineChangedAt: { type: Date, default: null },
  },
  { timestamps: true }
);

function isRiderEffectivelyOnline(r) {
  return !!(r && r.isActive !== false && r.isOnline === true);
}

const customerAccountSchema = new mongoose.Schema(
  {
    phone: { type: String, required: true, unique: true, match: /^[6-9]\d{9}$/ },
    secondaryPhone: { type: String, default: undefined, unique: true, sparse: true, match: /^[6-9]\d{9}$/ },
    mobileChangeUsed: { type: Boolean, default: false },
    mobileChangeRequest: {
      status: { type: String, enum: ['', 'PENDING', 'APPROVED', 'REJECTED'], default: '' },
      requestedPhone: { type: String, default: '' },
      requestedAt: { type: Date, default: null },
      reviewedAt: { type: Date, default: null },
      reviewedBy: { type: String, default: '' },
      reviewNote: { type: String, default: '', maxlength: 240 },
    },
    googleSub: { type: String, default: '' },
    googleName: { type: String, default: '', trim: true, maxlength: 100 },
    googleEmail: { type: String, default: '', trim: true, maxlength: 254 },
    passwordHash: { type: String, default: '' },
    primaryDeviceKey: { type: String, default: '', index: true },
    sessionVersion: { type: Number, default: 0 },
    savedAddresses: [{ label: { type: String, trim: true, maxlength: 32 }, address: { type: String, trim: true, maxlength: 250 }, lat: Number, lng: Number, accuracy: Number, updatedAt: { type: Date, default: Date.now } }],
    pinHash: { type: String, default: '' },
    pinCipher: { type: String, default: '' },
    customerName: { type: String, default: '', trim: true, maxlength: 100 },
    failedAttempts: { type: Number, default: 0, min: 0 },
    lockedUntil: { type: Date, default: null },
    lastVerifiedAt: { type: Date, default: null },
  },
  { timestamps: true }
);

const adCampaignSchema = new mongoose.Schema(
  {
    type: { type: String, enum: ['BANNER', 'SPONSORED_PRODUCT'], required: true, index: true },
    requestKey: { type: String, default: undefined, trim: true, maxlength: 100 },
    title: { type: String, required: true, trim: true, maxlength: 100 },
    imageUrl: { type: String, default: '', trim: true, maxlength: 900 },
    ownerShopId: { type: mongoose.Schema.Types.ObjectId, ref: 'Shop', required: true, index: true },
    linkType: { type: String, enum: ['SHOP', 'PRODUCT'], default: 'SHOP' },
    linkedShopId: { type: mongoose.Schema.Types.ObjectId, ref: 'Shop', default: null },
    linkedProductId: { type: mongoose.Schema.Types.ObjectId, ref: 'MenuItem', default: null, index: true },
    startAt: { type: Date, required: true, index: true },
    endAt: { type: Date, required: true, index: true },
    sortOrder: { type: Number, default: 0, min: 0 },
    feeAmount: { type: Number, default: 0, min: 0 },
    chargedAmount: { type: Number, default: 0, min: 0 },
    feeChargedAt: { type: Date, default: null },
    isActive: { type: Boolean, default: true, index: true },
    isArchived: { type: Boolean, default: false, index: true },
    views: { type: Number, default: 0, min: 0 },
    clicks: { type: Number, default: 0, min: 0 },
  },
  { timestamps: true }
);
adCampaignSchema.index({ isActive: 1, isArchived: 1, type: 1, startAt: 1, endAt: 1, sortOrder: 1 });
adCampaignSchema.index({ ownerShopId: 1, isArchived: 1, createdAt: -1 });
adCampaignSchema.index({ requestKey: 1 }, { unique: true, sparse: true });
walletTransactionSchema.index({ adCampaignId: 1, type: 1 }, { unique: true, partialFilterExpression: { adCampaignId: { $type: 'objectId' }, type: 'AD_FEE' } });

villageSchema.index({ isActive: 1, sortOrder: 1, nameEn: 1 });
shopSchema.index({ villageId: 1, isApproved: 1, isOpen: -1 });
walletTransactionSchema.index({ shopId: 1, createdAt: -1 });
menuItemSchema.index({ shopId: 1, sortOrder: 1, createdAt: 1 });
orderSchema.index({ shopId: 1, createdAt: -1 });
orderSchema.index({ shopId: 1, status: 1, createdAt: -1 });
orderSchema.index({ shopId: 1, phone: 1, createdAt: -1 });
orderSchema.index({ shopId: 1, 'assignedRider.riderId': 1 });
orderSchema.index({ createdAt: -1 });
orderSchema.index({ villageId: 1, status: 1, createdAt: -1 });
orderSchema.index({ phone: 1, createdAt: -1 });
orderSchema.index({ shopId: 1, couponCode: 1, phone: 1 });
couponSchema.index({ shopId: 1, code: 1 }, { unique: true });
couponSchema.index({ shopId: 1, isActive: 1, showOnStorefront: 1 });
blockedNumberSchema.index({ shopId: 1, phone: 1 }, { unique: true });
riderSchema.index({ shopId: 1, villageId: 1, phone: 1 }, { unique: true });
riderSchema.index({ villageId: 1, isPoolRider: 1, isActive: 1, isOnline: -1 });
riderSchema.index({ username: 1 }, { unique: true, sparse: true });
expenseSchema.index({ shopId: 1, expenseDate: -1, createdAt: -1 });
customerNoticeSchema.index({ isActive: 1, shopId: 1, createdAt: -1 });

const Village = mongoose.model('Village', villageSchema);
const Shop = mongoose.model('Shop', shopSchema);
const WalletTransaction = mongoose.model('WalletTransaction', walletTransactionSchema);
const MenuItem = mongoose.model('MenuItem', menuItemSchema);
const Order = mongoose.model('Order', orderSchema);
const StoreSettings = mongoose.model('StoreSettings', storeSettingsSchema);
const BlockedNumber = mongoose.model('BlockedNumber', blockedNumberSchema);
const Coupon = mongoose.model('Coupon', couponSchema);
const Expense = mongoose.model('Expense', expenseSchema);
const Rider = mongoose.model('Rider', riderSchema);
const AdCampaign = mongoose.model('AdCampaign', adCampaignSchema);
customerAccountSchema.index({ googleSub: 1 }, { unique: true, sparse: true, partialFilterExpression: { googleSub: { $type: 'string', $gt: '' } } });
customerAccountSchema.index({ secondaryPhone: 1 }, { unique: true, sparse: true });

const deviceBindingSchema = new mongoose.Schema({
  deviceKey: { type: String, required: true, unique: true, match: /^[a-f0-9]{64}$/ },
  phones: { type: [String], default: [] },
  googleSubs: { type: [String], default: [] },
  lastSeenAt: { type: Date, default: Date.now },
}, { timestamps: true });
const DeviceBinding = mongoose.model('DeviceBinding', deviceBindingSchema);
const CustomerAccount = mongoose.model('CustomerAccount', customerAccountSchema);
const customerGoogleNonceSchema = new mongoose.Schema({
  nonceHash: { type: String, required: true, unique: true },
  deviceKey: { type: String, required: true, match: /^[a-f0-9]{64}$/ },
  expiresAt: { type: Date, required: true },
  stage: { type: String, enum: ['issued', 'verified'], default: 'issued' },
  credentialHash: { type: String, default: '' },
  sub: { type: String, default: '' },
}, { timestamps: true });
customerGoogleNonceSchema.index({ expiresAt: 1 }, { expireAfterSeconds: 0 });
const CustomerGoogleNonce = mongoose.model('CustomerGoogleNonce', customerGoogleNonceSchema);
const customerPasswordCaptchaSchema = new mongoose.Schema({
  challengeId: { type: String, required: true, unique: true },
  phone: { type: String, required: true, index: true },
  deviceKey: { type: String, required: true, match: /^[a-f0-9]{64}$/ },
  answer: { type: String, required: true, select: false },
  attempts: { type: Number, default: 0, min: 0 },
  expiresAt: { type: Date, required: true },
}, { timestamps: true });
customerPasswordCaptchaSchema.index({ expiresAt: 1 }, { expireAfterSeconds: 0 });
const CustomerPasswordCaptcha = mongoose.model('CustomerPasswordCaptcha', customerPasswordCaptchaSchema);
const customerPasswordResetChallengeSchema = new mongoose.Schema({
  tokenHash: { type: String, required: true, unique: true },
  phone: { type: String, required: true, index: true },
  googleSub: { type: String, required: true },
  expiresAt: { type: Date, required: true },
  usedAt: { type: Date, default: null },
}, { timestamps: true });
customerPasswordResetChallengeSchema.index({ expiresAt: 1 }, { expireAfterSeconds: 0 });
const CustomerPasswordResetChallenge = mongoose.model('CustomerPasswordResetChallenge', customerPasswordResetChallengeSchema);
const customerGoogleRecoveryNonceSchema = new mongoose.Schema({
  nonceHash: { type: String, required: true, unique: true },
  expiresAt: { type: Date, required: true },
}, { timestamps: true });
customerGoogleRecoveryNonceSchema.index({ expiresAt: 1 }, { expireAfterSeconds: 0 });
const CustomerGoogleRecoveryNonce = mongoose.model('CustomerGoogleRecoveryNonce', customerGoogleRecoveryNonceSchema);
const PushSubscription = mongoose.model('PushSubscription', pushSubscriptionSchema);
const CustomerNotice = mongoose.model('CustomerNotice', customerNoticeSchema);

// ============================================================================
// ZERO-DEPENDENCY RFC 8291 (aes128gcm) + RFC 8292 (VAPID) WEB PUSH ENGINE
// Delivers 100% Free Lock-Screen Notifications to Customers, Vendors & Riders
// ============================================================================
let _cachedVapidKeys = null;

function generateVapidKeyPair() {
  const ecdh = crypto.createECDH('prime256v1');
  ecdh.generateKeys();
  return {
    publicKey: ecdh.getPublicKey(null, 'uncompressed').toString('base64url'),
    privateKey: ecdh.getPrivateKey().toString('base64url'),
  };
}

async function getOrInitVapidKeys() {
  if (_cachedVapidKeys) return _cachedVapidKeys;
  if (process.env.VAPID_PUBLIC_KEY && process.env.VAPID_PRIVATE_KEY) {
    _cachedVapidKeys = {
      publicKey: String(process.env.VAPID_PUBLIC_KEY).trim(),
      privateKey: String(process.env.VAPID_PRIVATE_KEY).trim(),
    };
    return _cachedVapidKeys;
  }
  let settings = await StoreSettings.findOne({ key: 'default' }).lean();
  if (settings && settings.vapidPublicKey && settings.vapidPrivateKeyEnc) {
    const decPriv = decryptCustomerPinForAdmin(settings.vapidPrivateKeyEnc);
    if (decPriv && decPriv.length >= 32) {
      _cachedVapidKeys = { publicKey: settings.vapidPublicKey, privateKey: decPriv };
      return _cachedVapidKeys;
    }
  }
  const fresh = generateVapidKeyPair();
  const encPriv = encryptCustomerPinForAdmin(fresh.privateKey);
  await StoreSettings.findOneAndUpdate(
    { key: 'default' },
    { $set: { vapidPublicKey: fresh.publicKey, vapidPrivateKeyEnc: encPriv } },
    { upsert: true }
  );
  _cachedVapidKeys = fresh;
  console.log('🔔 Initialized persistent VAPID keys in MongoDB for Free Web Push Notifications.');
  return _cachedVapidKeys;
}

const ALLOWED_PUSH_HOST_PATTERNS = [
  /\.googleapis\.com$/i,
  /\.google\.com$/i,
  /\.mozilla\.com$/i,
  /\.mozaws\.net$/i,
  /\.push\.apple\.com$/i,
  /\.notify\.windows\.com$/i,
  /\.wns\.windows\.com$/i,
  /\.samsungosp\.com$/i,
];

function isSafePushEndpoint(rawUrl) {
  try {
    const u = new URL(String(rawUrl || ''));
    if (u.protocol !== 'https:') return false;
    return ALLOWED_PUSH_HOST_PATTERNS.some((re) => re.test(u.hostname));
  } catch {
    return false;
  }
}

function createVapidAuthHeader(endpointUrl, publicKeyB64, privateKeyB64) {
  const origin = new URL(endpointUrl).origin;
  const pubBuf = Buffer.from(publicKeyB64, 'base64url');
  const privBuf = Buffer.from(privateKeyB64, 'base64url');
  if (pubBuf.length !== 65 || pubBuf[0] !== 0x04 || privBuf.length !== 32) {
    throw new Error('Invalid VAPID key dimensions');
  }
  const keyObj = crypto.createPrivateKey({
    key: {
      kty: 'EC',
      crv: 'P-256',
      x: pubBuf.subarray(1, 33).toString('base64url'),
      y: pubBuf.subarray(33, 65).toString('base64url'),
      d: privBuf.toString('base64url'),
    },
    format: 'jwk',
  });
  const header = Buffer.from(JSON.stringify({ typ: 'JWT', alg: 'ES256' })).toString('base64url');
  const nowSec = Math.floor(Date.now() / 1000);
  const payload = Buffer.from(
    JSON.stringify({
      aud: origin,
      exp: nowSec + 12 * 3600,
      sub: process.env.VAPID_SUBJECT || 'mailto:khohgaonrasoi123@gmail.com',
    })
  ).toString('base64url');
  const unsigned = `${header}.${payload}`;
  const sig = crypto
    .sign('sha256', Buffer.from(unsigned), { key: keyObj, dsaEncoding: 'ieee-p1363' })
    .toString('base64url');
  return `vapid t=${unsigned}.${sig}, k=${publicKeyB64}`;
}

function hkdfExtractExpandSingle(saltBuf, ikmBuf, infoBuf, outLen) {
  const prk = crypto.createHmac('sha256', saltBuf).update(ikmBuf).digest();
  const okm = crypto
    .createHmac('sha256', prk)
    .update(Buffer.concat([infoBuf, Buffer.from([0x01])]))
    .digest();
  return okm.subarray(0, outLen);
}

function encryptWebPushPayload(p256dhB64, authB64, jsonString) {
  const uaPub = Buffer.from(String(p256dhB64 || ''), 'base64url');
  const authSecret = Buffer.from(String(authB64 || ''), 'base64url');
  if (uaPub.length !== 65 || uaPub[0] !== 0x04) throw new Error('Invalid subscriber p256dh key');
  if (authSecret.length !== 16) throw new Error('Invalid subscriber auth secret');

  const asEcdh = crypto.createECDH('prime256v1');
  asEcdh.generateKeys();
  const asPub = asEcdh.getPublicKey(null, 'uncompressed');
  const sharedSecret = asEcdh.computeSecret(uaPub);
  const salt = crypto.randomBytes(16);

  const keyInfo = Buffer.concat([Buffer.from('WebPush: info\0', 'utf8'), uaPub, asPub]);
  const ikm = hkdfExtractExpandSingle(authSecret, sharedSecret, keyInfo, 32);
  const cek = hkdfExtractExpandSingle(salt, ikm, Buffer.from('Content-Encoding: aes128gcm\0', 'utf8'), 16);
  const nonce = hkdfExtractExpandSingle(salt, ikm, Buffer.from('Content-Encoding: nonce\0', 'utf8'), 12);

  const plainBuf = Buffer.from(String(jsonString || '{}'), 'utf8').subarray(0, 3600);
  const paddedPlain = Buffer.concat([plainBuf, Buffer.from([0x02])]);
  const cipher = crypto.createCipheriv('aes-128-gcm', cek, nonce);
  const encryptedRecord = Buffer.concat([cipher.update(paddedPlain), cipher.final(), cipher.getAuthTag()]);

  const rsBuf = Buffer.alloc(4);
  rsBuf.writeUInt32BE(4096, 0);
  return Buffer.concat([salt, rsBuf, Buffer.from([asPub.length]), asPub, encryptedRecord]);
}

async function sendSingleWebPush(subDoc, payloadObj, { urgency = 'high', ttl = 43200, topic = '' } = {}) {
  try {
    if (!subDoc || !subDoc.endpoint || !subDoc.keys || !isSafePushEndpoint(subDoc.endpoint)) {
      return { ok: false, expired: false };
    }
    const vapid = await getOrInitVapidKeys();
    const bodyBuf = encryptWebPushPayload(subDoc.keys.p256dh, subDoc.keys.auth, JSON.stringify(payloadObj));
    const authHdr = createVapidAuthHeader(subDoc.endpoint, vapid.publicKey, vapid.privateKey);

    const headers = {
      Authorization: authHdr,
      'Content-Encoding': 'aes128gcm',
      'Content-Type': 'application/octet-stream',
      'Content-Length': String(bodyBuf.length),
      TTL: String(ttl),
      Urgency: urgency,
    };
    if (topic && /^[a-zA-Z0-9_-]{1,32}$/.test(topic)) {
      headers.Topic = topic;
    }

    const res = await fetch(subDoc.endpoint, {
      method: 'POST',
      headers,
      body: bodyBuf,
      redirect: 'manual',
      signal: AbortSignal.timeout(10000),
    });

    if (res.status === 404 || res.status === 410) {
      await PushSubscription.deleteOne({ _id: subDoc._id }).catch(() => {});
      return { ok: false, expired: true };
    }
    return { ok: res.status >= 200 && res.status < 300, status: res.status };
  } catch {
    return { ok: false, expired: false };
  }
}

async function dispatchWebPushFilter(filter, payloadObj, opts = {}) {
  try {
    const subs = await PushSubscription.find(filter).limit(1500).lean();
    if (!subs.length) return { sent: 0, total: 0 };
    let sent = 0;
    const batchSize = 25;
    for (let i = 0; i < subs.length; i += batchSize) {
      const slice = subs.slice(i, i + batchSize);
      const results = await Promise.all(slice.map((s) => sendSingleWebPush(s, payloadObj, opts)));
      sent += results.filter((r) => r.ok).length;
    }
    return { sent, total: subs.length };
  } catch (err) {
    console.error('dispatchWebPushFilter error:', err);
    return { sent: 0, total: 0 };
  }
}

// ----------------------------------------------------------------------------
// 3. INITIAL DATABASE SEEDING & HELPERS
// ----------------------------------------------------------------------------

const DEFAULT_CATEGORY_SORT_ORDER = {
  FOOD_BAKERY: 10,
  KIRANA: 20,
  SWEETS_DAIRY: 30,
  VEG_FRUITS: 40,
  CLOTHING: 50,
  FOOTWEAR: 60,
  ELECTRONICS: 70,
  MEDICAL: 80,
  STATIONERY: 90,
  GENERAL: 100,
  // Legacy keys kept for backward compatibility
  Snacks: 10,
  'Fast Food': 20,
  Chinese: 30,
  Meals: 40,
  Combos: 50,
  'Cold Drinks': 60,
  Beverages: 70,
};

const DEFAULT_MENU_ITEMS = [
  {
    nameHi: 'गरमा-गरम समोसा',
    nameEn: 'Samosa',
    descHi: 'तीखी हरी और मीठी इमली चटनी के साथ (1 पीस)',
    descEn: 'Crispy potato-stuffed pastry with green & tamarind chutney (1 pc)',
    category: 'Snacks',
    sellingPrice: 22,
    makingCost: 15,
    imageUrl: 'https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80',
    inStock: true,
    stockCount: null,
    isVeg: true,
    isPopular: true,
    sortOrder: 1,
  },
  {
    nameHi: 'पैटीज़',
    nameEn: 'Patties',
    descHi: 'खस्ता बेक्ड पफ पेस्ट्री चटपटे मसाले के साथ (1 पीस)',
    descEn: 'Flaky golden puff pastry filled with spiced masala (1 pc)',
    category: 'Snacks',
    sellingPrice: 32,
    makingCost: 25,
    imageUrl: 'https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10',
    inStock: true,
    stockCount: null,
    isVeg: true,
    isPopular: false,
    sortOrder: 2,
  },
  {
    nameHi: 'ब्रेड पकौड़ा',
    nameEn: 'Bread Pakora',
    descHi: 'मसाला आलू स्टफिंग वाला कुरकुरा ब्रेड पकौड़ा',
    descEn: 'Golden gram-flour battered bread stuffed with spiced potato',
    category: 'Snacks',
    sellingPrice: 30,
    makingCost: 25,
    imageUrl: 'https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg',
    inStock: true,
    stockCount: null,
    isVeg: true,
    isPopular: false,
    sortOrder: 3,
  },
  {
    nameHi: 'वेज बर्गर',
    nameEn: 'Veg Burger',
    descHi: 'क्रिस्पी आलू टिक्की, प्याज़, टमाटर और स्पेशल सॉस',
    descEn: 'Crispy aloo tikki patty, fresh veggies & tangy house sauce',
    category: 'Fast Food',
    sellingPrice: 32,
    makingCost: 25,
    imageUrl: 'https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80',
    inStock: true,
    stockCount: null,
    isVeg: true,
    isPopular: true,
    sortOrder: 4,
  },
  {
    nameHi: 'वेज चाउमीन (मीडियम प्लेट)',
    nameEn: 'Veg Chowmein (Medium)',
    descHi: 'ताज़ी सब्ज़ियों और देसी मसालों के साथ मीडियम प्लेट',
    descEn: 'Street-style stir-fried noodles tossed with crunchy veggies (Medium)',
    category: 'Chinese',
    sellingPrice: 35,
    makingCost: 30,
    imageUrl: 'https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80',
    inStock: true,
    stockCount: null,
    isVeg: true,
    isPopular: true,
    sortOrder: 6,
  },
  {
    nameHi: 'एग चाउमीन (लार्ज)',
    nameEn: 'Egg Chowmein (Large)',
    descHi: 'डबल अंडे और स्पाइसी सॉस के साथ गरम फुल लार्ज चाउमीन',
    descEn: 'Large wok-tossed noodles with double scrambled egg & chili sauce',
    category: 'Chinese',
    sellingPrice: 60,
    makingCost: 50,
    imageUrl: 'https://www.easycookingwithmolly.com/wp-content/uploads/2023/04/indian-style-egg-chow-mein-recipe.jpg',
    inStock: true,
    stockCount: null,
    isVeg: false,
    isPopular: false,
    sortOrder: 8,
  },
  {
    nameHi: 'वेज मोमोज़ (10 पीस)',
    nameEn: 'Veg Momos (10 Pcs)',
    descHi: 'तीखी लाल मोमो चटनी के साथ गरम स्टीम्ड मोमोज़',
    descEn: 'Steamed dumplings (10 pcs) served with fiery red garlic chutney',
    category: 'Chinese',
    sellingPrice: 57,
    makingCost: 40,
    imageUrl: 'https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg',
    inStock: true,
    stockCount: null,
    isVeg: true,
    isPopular: true,
    sortOrder: 10,
  },
  {
    nameHi: 'कचौड़ी सब्ज़ी (2 पीस)',
    nameEn: 'Kachori Sabzi',
    descHi: '2 खस्ता कचौड़ी और चटपटी आलू रसेदार सब्ज़ी',
    descEn: '2 crispy dal kachoris paired with spicy homestyle aloo sabzi',
    category: 'Meals',
    sellingPrice: 22,
    makingCost: 15,
    imageUrl: 'https://media.istockphoto.com/id/2235590451/photo/traditional-indian-kachori-with-aloo-sabzi-and-chole.jpg?s=612x612&w=0&k=20&c=Yc4eJZiX_Ye7A35TzgDi8LgCerOT2kSSnkg2pS1CSJM=',
    inStock: true,
    stockCount: null,
    isVeg: true,
    isPopular: false,
    sortOrder: 11,
  },
];

async function settleOrderPlatformFee(orderId, targetStatus, { allowRefund = false, refundReason = '' } = {}) {
  if (!orderId || !mongoose.Types.ObjectId.isValid(orderId)) return null;
  const shouldDeductStatuses = ['Accepted', 'Delivered', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery'];
  if (shouldDeductStatuses.includes(targetStatus)) {
    const dedFilter =
      targetStatus === 'Delivered'
        ? { _id: orderId, platformFeeDeducted: false, platformFee: { $gt: 0 }, shopId: { $ne: null } }
        : { _id: orderId, source: 'Website', platformFeeDeducted: false, platformFee: { $gt: 0 }, shopId: { $ne: null } };
    const claimed = await Order.findOneAndUpdate(
      dedFilter,
      { $set: { platformFeeDeducted: true } },
      { returnDocument: 'after' }
    ).lean();
    if (!claimed) return null;
    const fee = Math.round(Number(claimed.platformFee || 0));
    if (fee <= 0) return null;
    const updatedShop = await Shop.findByIdAndUpdate(
      claimed.shopId,
      { $inc: { walletBalance: -fee, totalPlatformFeesPaid: fee } },
      { returnDocument: 'after' }
    ).lean();
    if (updatedShop) {
      await WalletTransaction.create({
        shopId: claimed.shopId,
        type: 'ORDER_FEE',
        amount: -fee,
        balanceAfter: updatedShop.walletBalance,
        orderId: claimed._id,
        orderNumber: claimed.orderNumber || '',
        note: `Platform fee (${targetStatus === 'Delivered' ? 'Delivered' : 'Accepted'}) for order ${claimed.orderNumber || ''}`.trim(),
        createdBy: 'SYSTEM',
      }).catch((e) => console.error('WalletTransaction ORDER_FEE log error:', e));
      invalidatePublicReadCache(claimed.shopId);
    }
    return { action: 'DEDUCTED', fee, balanceAfter: updatedShop ? updatedShop.walletBalance : null };
  }
  if (!shouldDeductStatuses.includes(targetStatus)) {
    // SECURITY: Never refund platform fees automatically unless explicitly authorized by SUPER_ADMIN or verified Customer 5-min cancel
    if (!allowRefund) return null;
    const refunded = await Order.findOneAndUpdate(
      { _id: orderId, platformFeeDeducted: true, platformFee: { $gt: 0 }, shopId: { $ne: null } },
      { $set: { platformFeeDeducted: false } },
      { returnDocument: 'after' }
    ).lean();
    if (!refunded) return null;
    const fee = Math.round(Number(refunded.platformFee || 0));
    if (fee <= 0) return null;
    const updatedShop = await Shop.findByIdAndUpdate(
      refunded.shopId,
      { $inc: { walletBalance: fee, totalPlatformFeesPaid: -fee } },
      { returnDocument: 'after' }
    ).lean();
    if (updatedShop) {
      await WalletTransaction.create({
        shopId: refunded.shopId,
        type: 'FEE_REFUND',
        amount: fee,
        balanceAfter: updatedShop.walletBalance,
        orderId: refunded._id,
        orderNumber: refunded.orderNumber || '',
        note: refundReason
          ? `${refundReason} (${refunded.orderNumber || ''})`.trim()
          : `Platform fee refunded (${targetStatus}) for order ${refunded.orderNumber || ''}`.trim(),
        createdBy: refundReason ? 'SYSTEM' : 'SUPER_ADMIN',
      }).catch((e) => console.error('WalletTransaction FEE_REFUND log error:', e));
      invalidatePublicReadCache(refunded.shopId);
    }
    return { action: 'REFUNDED', fee, balanceAfter: updatedShop ? updatedShop.walletBalance : null };
  }
  return null;
}

async function dropLegacySingleUniqueIndexesSafely() {
  const drops = [
    [Coupon.collection, 'code_1'],
    [BlockedNumber.collection, 'phone_1'],
    [Rider.collection, 'phone_1'],
    [Rider.collection, 'shopId_1_phone_1'],
  ];
  for (const [col, idxName] of drops) {
    try {
      const exists = await col.indexExists(idxName);
      if (exists) {
        await col.dropIndex(idxName);
        console.log(`🔧 Dropped legacy unique index ${col.collectionName}.${idxName} for multi-shop support.`);
      }
    } catch {
      // Ignore if collection does not exist yet or index already dropped
    }
  }
}

async function seedDatabaseIfEmpty() {
  await dropLegacySingleUniqueIndexesSafely();

  let legacySettings = await StoreSettings.findOne({ key: 'default' }).lean();
  if (!legacySettings) {
    legacySettings = (await StoreSettings.create({ key: 'default' })).toObject();
    console.log('✅ Seeded default StoreSettings.');
  }

  let defaultVillage = await Village.findOne({ slug: 'khoh' });
  if (!defaultVillage) {
    defaultVillage = await Village.findOne({}).sort({ sortOrder: 1, createdAt: 1 });
  }
  if (!defaultVillage) {
    defaultVillage = await Village.create({
      nameHi: 'खोह',
      nameEn: 'Khoh',
      slug: 'khoh',
      district: 'Deeg / Bharatpur',
      isActive: true,
      sortOrder: 0,
    });
    console.log('✅ Seeded default Village: Khoh.');
  }
  _cachedDefaultVillageId = defaultVillage._id;

  let defaultShop = await Shop.findOne({ isDefault: true });
  if (!defaultShop) {
    defaultShop = await Shop.findOne({}).sort({ createdAt: 1 });
  }
  if (!defaultShop) {
    const cleanSupPhone = normalizeIndianPhone(legacySettings.supportPhone || '');
    const defaultPwd = String(process.env.ADMIN_PASSWORD || '').trim();
    if (!defaultPwd) throw new Error('ADMIN_PASSWORD is missing. Set it in environment variables before seeding.');
    defaultShop = await Shop.create({
      villageId: defaultVillage._id,
      nameHi: legacySettings.shopNameHi || 'हाटलो',
      nameEn: legacySettings.shopNameEn || 'HaatLo',
      slug: 'khoh-gaon-rasoi',
      taglineHi: 'ताज़ा समोसा, बर्गर, चाउमीन, मोमोज़ और कोल्ड ड्रिंक्स',
      taglineEn: 'Fresh Samosa, Burger, Chowmein, Momos & Cold Drinks',
      ownerName: 'Pawan Verma',
      ownerPhone: cleanSupPhone || '9000000001',
      passwordHash: hashVendorPassword(defaultPwd),
      isDefault: true,
      isApproved: true,
      isOpen: legacySettings.isOpen !== false,
      deliveryCharge: 0,
      freeDeliveryAbove: 0,
      minOrderAmount: 0,
      deliveryRadiusKm: legacySettings.deliveryRadiusKm ?? null,
      openHoursHi: legacySettings.openHoursHi || 'सुबह 9:00 बजे से रात 9:30 बजे तक',
      openHoursEn: legacySettings.openHoursEn || '9:00 AM – 9:30 PM',
      supportPhone: legacySettings.supportPhone || '',
      upiId: legacySettings.upiId || '',
      announcementHi: legacySettings.announcementHi || '',
      announcementEn: legacySettings.announcementEn || '',
      timerTitleHi: legacySettings.timerTitleHi || '',
      timerTitleEn: legacySettings.timerTitleEn || '',
      timerEndsAt: legacySettings.timerEndsAt || null,
      platformFeePerOrder: 0,
      walletBalance: 0,
      walletMinLimit: -50,
    });
    console.log('✅ Created flagship default Shop from existing StoreSettings.');
  }
  _cachedDefaultShopId = defaultShop._id;

  // Backfill legacy single-shop records cleanly to defaultShop
  const missingShopFilter = { $or: [{ shopId: { $exists: false } }, { shopId: null }] };
  await Promise.all([
    MenuItem.updateMany(missingShopFilter, { $set: { shopId: defaultShop._id } }),
    Order.updateMany(missingShopFilter, {
      $set: {
        shopId: defaultShop._id,
        villageId: defaultVillage._id,
        shopNameHi: defaultShop.nameHi,
        shopNameEn: defaultShop.nameEn,
        villageNameHi: defaultVillage.nameHi,
        villageNameEn: defaultVillage.nameEn,
      },
    }),
    Expense.updateMany(missingShopFilter, { $set: { shopId: defaultShop._id } }),
    Rider.updateMany(missingShopFilter, { $set: { shopId: defaultShop._id } }),
    Coupon.updateMany(missingShopFilter, { $set: { shopId: defaultShop._id } }),
  ]);

  const menuCount = await MenuItem.countDocuments({ shopId: defaultShop._id });
  if (menuCount === 0) {
    const seedSource = Array.isArray(CLEAN_MENU_CATALOG) && CLEAN_MENU_CATALOG.length > 0
      ? CLEAN_MENU_CATALOG.map(({ legacyEn, ...rest }) => ({ ...rest, stockCount: null, shopId: defaultShop._id }))
      : DEFAULT_MENU_ITEMS.map((it) => ({ ...it, shopId: defaultShop._id }));
    await MenuItem.insertMany(seedSource);
    console.log(`✅ Seeded ${seedSource.length} default village menu items.`);
  }
}

async function getStoreSettings(shopId = null) {
  let shop = null;
  if (shopId && mongoose.Types.ObjectId.isValid(shopId)) {
    shop = await Shop.findById(shopId).populate('villageId').lean();
  }
  if (!shop) {
    shop = await getDefaultShop();
  }
  if (shop) {
    return mapShopToStoreSettings(shop, shop.villageId);
  }
  let settings = await StoreSettings.findOne({ key: 'default' }).lean();
  if (!settings) {
    settings = (await StoreSettings.create({ key: 'default' })).toObject();
  }
  return settings;
}

async function evaluateCouponAndTotals(subtotal, settings, rawCouponCode, rawPhone = '', cartLines = null, shopId = null, options = {}) {
  let smallCartWaived =
    Number(settings?.freeDeliveryAbove) > 0 && Number(subtotal) >= Number(settings.freeDeliveryAbove);
  let discountAmount = 0;
  let freeDeliveryWaived = false;
  let appliedCoupon = null;

  const cleanCode = typeof rawCouponCode === 'string' ? rawCouponCode.trim().toUpperCase() : '';
  if (cleanCode) {
    // A coupon can never be evaluated without a verified shop context. The shop ID
    // comes from server-resolved shop/menu ownership, not from a coupon's code alone.
    if (!shopId || !mongoose.Types.ObjectId.isValid(String(shopId))) {
      return { errorCode: 'COUPON_SHOP_REQUIRED', error: 'Shop context is required to validate this coupon.' };
    }
    const couponQuery = { code: cleanCode, isActive: true, shopId: new mongoose.Types.ObjectId(String(shopId)) };
    const coupon = await Coupon.findOne(couponQuery).lean();
    if (!coupon) {
      return { errorCode: 'INVALID_COUPON', error: 'Invalid or inactive coupon code.' };
    }
    if (coupon.expiresAt && new Date() > new Date(coupon.expiresAt)) {
      return { errorCode: 'COUPON_EXPIRED', error: `Coupon ${coupon.code} has expired.` };
    }
    if (coupon.usageLimit > 0 && (coupon.usedCount || 0) >= coupon.usageLimit) {
      return { errorCode: 'COUPON_LIMIT_REACHED', error: `Coupon ${coupon.code} usage limit (${coupon.usageLimit}) is full and can no longer be applied.` };
    }
    if (subtotal < (coupon.minOrderAmount || 0)) {
      return {
        errorCode: 'COUPON_MIN_ORDER',
        error: `Minimum order of ₹${coupon.minOrderAmount} required for coupon ${coupon.code}.`,
        minOrderAmount: coupon.minOrderAmount,
      };
    }

    const cleanPhone = normalizeIndianPhone(rawPhone || '');
    if (cleanPhone) {
      const orderScope = shopId && mongoose.Types.ObjectId.isValid(shopId) ? { shopId } : {};
      if (coupon.firstOrderOnly) {
        const priorOrders = await Order.countDocuments({
          ...orderScope,
          phone: cleanPhone,
          status: { $ne: 'Cancelled' },
        });
        if (priorOrders > 0) {
          return {
            errorCode: 'COUPON_FIRST_ORDER_ONLY',
            error: `Coupon ${coupon.code} is valid only on your first order.`,
          };
        }
      }
      if (coupon.perUserLimit > 0) {
        const userUsed = await Order.countDocuments({
          ...orderScope,
          phone: cleanPhone,
          couponCode: coupon.code,
          status: { $ne: 'Cancelled' },
        });
        if (userUsed >= coupon.perUserLimit) {
          return {
            errorCode: 'COUPON_USER_LIMIT',
            error: `You have already used coupon ${coupon.code} (${coupon.perUserLimit}x limit per mobile).`,
          };
        }
      }
    }

    const cats = Array.isArray(coupon.applicableCategories) ? coupon.applicableCategories.filter(Boolean) : [];
    const itemIds = Array.isArray(coupon.applicableItemIds) ? coupon.applicableItemIds.map((x) => String(x)) : [];
    let eligibleSubtotal = subtotal;

    if (cats.length > 0 || itemIds.length > 0) {
      if (!Array.isArray(cartLines) || cartLines.length === 0) {
        const targetNames = cats.length > 0 ? cats.join(', ') : 'selected items';
        return {
          errorCode: 'COUPON_ITEMS_REQUIRED',
          error: `Coupon ${coupon.code} is valid only on: ${targetNames}. Please add eligible items to cart.`,
        };
      }
      const normalizedCouponCats = cats.map((c) => normalizeMainCategory(c, settings?.shopType || ''));
      eligibleSubtotal = 0;
      for (const line of cartLines) {
        const lineMainCat = normalizeMainCategory(line.category, settings?.shopType || '');
        const matchCat =
          cats.length > 0 &&
          (cats.includes(line.category) || normalizedCouponCats.includes(lineMainCat));
        const matchItem = itemIds.length > 0 && itemIds.includes(String(line.menuItemId));
        if (matchCat || matchItem) {
          eligibleSubtotal += (line.sellingPrice || 0) * (line.quantity || 0);
        }
      }
      if (eligibleSubtotal <= 0) {
        const targetNames = cats.length > 0 ? cats.join(', ') : 'selected items';
        return {
          errorCode: 'COUPON_ITEM_NOT_ELIGIBLE',
          error: `Coupon ${coupon.code} is valid only on: ${targetNames}.`,
        };
      }
    }

    const effectiveTarget =
      coupon.applyTarget || (coupon.discountType === 'FREE_DELIVERY' ? 'FREE_DELIVERY' : coupon.freeDeliveryIncluded ? 'BOTH' : 'ITEMS');

    if (effectiveTarget === 'FREE_DELIVERY' || coupon.discountType === 'FREE_DELIVERY') {
      freeDeliveryWaived = true;
      smallCartWaived = true;
    } else {
      if (coupon.discountType === 'FLAT') {
        discountAmount = Math.min(eligibleSubtotal, roundMoney(coupon.discountValue));
      } else if (coupon.discountType === 'PERCENT') {
        let calc = roundMoney((eligibleSubtotal * coupon.discountValue) / 100);
        if (coupon.maxDiscount > 0) calc = Math.min(calc, roundMoney(coupon.maxDiscount));
        discountAmount = Math.min(eligibleSubtotal, calc);
      }
      if (effectiveTarget === 'BOTH' || coupon.freeDeliveryIncluded) {
        freeDeliveryWaived = true;
        smallCartWaived = true;
      }
    }
    appliedCoupon = coupon;
  }

  const bill = computeOrderBillCharges(subtotal, settings, { discountAmount });
  if (bill.error) {
    if (!(options?.allowMissingBillingBand === true && bill.errorCode === 'BILLING_BAND_UNCOVERED')) return bill;
    return {
      billingBandId: '', feeBreakdown: [], packagingCharge: 0, handlingFee: 0,
      smallCartFee: 0, smallCartThreshold: 0, customerPlatformFee: 0,
      customerPlatformFeeMrp: 0, deliveryCharge: 0, baseDeliveryCharge: 0,
      discountAmount, couponCode: appliedCoupon ? appliedCoupon.code : '', appliedCoupon, freeDeliveryWaived,
      totalAmount: roundMoney(Math.max(0, subtotal - discountAmount)),
    };
  }
  const pricing = {
    billingBandId: bill.bandId,
    feeBreakdown: bill.feeBreakdown,
    packagingCharge: bill.packagingCharge,
    handlingFee: bill.handlingFee,
    smallCartFee: bill.smallCartFee,
    smallCartThreshold: bill.smallCartThreshold,
    customerPlatformFee: bill.customerPlatformFee,
    customerPlatformFeeMrp: bill.customerPlatformFeeMrp,
    deliveryCharge: bill.deliveryCharge,
    baseDeliveryCharge: bill.baseDeliveryCharge,
    discountAmount,
    couponCode: appliedCoupon ? appliedCoupon.code : '',
    appliedCoupon,
    freeDeliveryWaived,
    totalAmount: bill.totalAmount,
  };
  if (freeDeliveryWaived) {
    const priorDelivery = Number(pricing.deliveryCharge || 0);
    pricing.deliveryCharge = 0;
    pricing.baseDeliveryCharge = 0;
    pricing.feeBreakdown = pricing.feeBreakdown.filter((fee) => fee.key !== 'deliveryPartner');
    pricing.totalAmount = roundMoney(Math.max(0, pricing.totalAmount - priorDelivery));
    recomputeGstOnFeeChange(pricing, subtotal, discountAmount, settings);
  }
  return pricing;
}

// Consolidate duplicate (menuItemId + variantId) entries, validate items/variants/stock without mutating DB yet
async function prepareOrderItems(rawItems, enforceStock = true, shopId = null) {
  if (!Array.isArray(rawItems) || rawItems.length === 0) {
    return { errorCode: 'EMPTY_CART', error: 'Your cart is empty.' };
  }

  const consolidated = new Map(); // compositeKey `${idStr}::${vid}` -> { idStr, vid, qty }
  const uniqueIds = new Set();
  for (const row of rawItems) {
    if (!row || typeof row !== 'object') {
      return { errorCode: 'INVALID_ITEM', error: 'One or more items in your cart are invalid.' };
    }
    const idStr = String(row.menuItemId || '');
    const vid = typeof row.variantId === 'string' ? row.variantId.trim().slice(0, 40) : '';
    const qty = parseInt(row.quantity, 10);
    if (!mongoose.Types.ObjectId.isValid(idStr) || !Number.isInteger(qty) || qty < 1 || qty > 100) {
      return { errorCode: 'INVALID_ITEM', error: 'One or more items in your cart are invalid.' };
    }
    uniqueIds.add(idStr);
    const compKey = `${idStr}::${vid}`;
    const prev = consolidated.get(compKey);
    if (prev) prev.qty += qty;
    else consolidated.set(compKey, { idStr, vid, qty });
  }

  const itemQuery = { _id: { $in: [...uniqueIds] } };
  if (shopId && mongoose.Types.ObjectId.isValid(shopId)) {
    itemQuery.shopId = shopId;
  }
  const dbItems = await MenuItem.find(itemQuery).lean();
  const dbItemMap = new Map(dbItems.map((doc) => [String(doc._id), doc]));

  const orderItems = [];
  let subtotal = 0;
  let totalMakingCost = 0;
  const stockDecrements = [];

  for (const { idStr, vid, qty } of consolidated.values()) {
    const dbItem = dbItemMap.get(idStr);
    if (!dbItem) {
      return { errorCode: 'INVALID_ITEM', error: 'One or more items in your cart no longer exist.' };
    }

    const hasVariants = Array.isArray(dbItem.variants) && dbItem.variants.length > 0;
    if (hasVariants) {
      // If product has variants (Size/Weight/Color/Number), require a valid variant (or pick sole variant if only 1)
      let matchedVar = vid ? dbItem.variants.find((v) => String(v.vid) === vid) : null;
      if (!matchedVar && !vid && dbItem.variants.length === 1) {
        matchedVar = dbItem.variants[0];
      }
      if (!matchedVar) {
        return {
          errorCode: 'VARIANT_REQUIRED',
          error: `कृपया "${dbItem.nameHi || dbItem.nameEn}" का साइज़ / वजन / विकल्प चुनें।`,
          itemNameEn: dbItem.nameEn,
          itemNameHi: dbItem.nameHi,
        };
      }
      if (enforceStock && (!dbItem.inStock || matchedVar.inStock === false)) {
        return {
          errorCode: 'OUT_OF_STOCK',
          error: `${dbItem.nameEn} (${matchedVar.labelEn || matchedVar.labelHi}) is currently out of stock.`,
          itemNameEn: `${dbItem.nameEn} (${matchedVar.labelEn || matchedVar.labelHi})`,
          itemNameHi: `${dbItem.nameHi} (${matchedVar.labelHi})`,
        };
      }
      if (
        enforceStock &&
        matchedVar.stockCount !== null &&
        matchedVar.stockCount !== undefined &&
        qty > matchedVar.stockCount
      ) {
        return {
          errorCode: 'INSUFFICIENT_STOCK',
          error: `Only ${matchedVar.stockCount} left for ${dbItem.nameEn} (${matchedVar.labelEn || matchedVar.labelHi}).`,
          itemNameEn: `${dbItem.nameEn} (${matchedVar.labelEn || matchedVar.labelHi})`,
          itemNameHi: `${dbItem.nameHi} (${matchedVar.labelHi})`,
          available: matchedVar.stockCount,
        };
      }

      const vSell = Number(matchedVar.sellingPrice ?? dbItem.sellingPrice) || 0;
      const vCost = Number(matchedVar.makingCost ?? dbItem.makingCost) || 0;
      const vLabelHi = matchedVar.labelHi || [matchedVar.size, matchedVar.color].filter(Boolean).join(' • ');
      const vLabelEn = matchedVar.labelEn || vLabelHi;

      subtotal += vSell * qty;
      totalMakingCost += vCost * qty;
      orderItems.push({
        menuItemId: dbItem._id,
        variantId: String(matchedVar.vid),
        variantLabelHi: vLabelHi,
        variantLabelEn: vLabelEn,
        unitText: dbItem.unitText || '',
        nameHi: dbItem.nameHi,
        nameEn: dbItem.nameEn,
        category: dbItem.category || 'Snacks',
        quantity: qty,
        sellingPrice: vSell,
        mrpPrice: dbItem.mrpMode === 'MRP' ? Math.max(vSell, Number(matchedVar.mrpPrice ?? dbItem.mrpPrice ?? 0) || 0) : 0,
        mrpMode: dbItem.mrpMode || null,
        makingCost: vCost,
      });

      if (matchedVar.stockCount !== null && matchedVar.stockCount !== undefined) {
        const decQty = enforceStock ? qty : Math.min(matchedVar.stockCount, qty);
        if (decQty > 0) stockDecrements.push({ id: dbItem._id, vid: String(matchedVar.vid), qty: decQty });
      }
      continue;
    }

    if (enforceStock && !dbItem.inStock) {
      return {
        errorCode: 'OUT_OF_STOCK',
        error: `${dbItem.nameEn} is currently out of stock.`,
        itemNameEn: dbItem.nameEn,
        itemNameHi: dbItem.nameHi,
      };
    }
    if (enforceStock && dbItem.stockCount !== null && dbItem.stockCount !== undefined && qty > dbItem.stockCount) {
      return {
        errorCode: 'INSUFFICIENT_STOCK',
        error: `Only ${dbItem.stockCount} left for ${dbItem.nameEn}.`,
        itemNameEn: dbItem.nameEn,
        itemNameHi: dbItem.nameHi,
        available: dbItem.stockCount,
      };
    }

    subtotal += dbItem.sellingPrice * qty;
    totalMakingCost += dbItem.makingCost * qty;
    orderItems.push({
      menuItemId: dbItem._id,
      variantId: '',
      variantLabelHi: '',
      variantLabelEn: '',
      unitText: dbItem.unitText || '',
      nameHi: dbItem.unitText ? `${dbItem.nameHi} (${dbItem.unitText})` : dbItem.nameHi,
      nameEn: dbItem.unitText ? `${dbItem.nameEn} (${dbItem.unitText})` : dbItem.nameEn,
      category: dbItem.category || 'Snacks',
      quantity: qty,
      sellingPrice: dbItem.sellingPrice,
      mrpPrice: dbItem.mrpMode === 'MRP' ? Math.max(Number(dbItem.sellingPrice || 0), Number(dbItem.mrpPrice || 0)) : 0,
      mrpMode: dbItem.mrpMode || null,
      makingCost: dbItem.makingCost,
    });

    if (dbItem.stockCount !== null && dbItem.stockCount !== undefined) {
      const decQty = enforceStock ? qty : Math.min(dbItem.stockCount, qty);
      if (decQty > 0) stockDecrements.push({ id: dbItem._id, vid: '', qty: decQty });
    }
  }

  return { orderItems, subtotal, totalMakingCost, stockDecrements };
}

// Atomically decrement limited-stock items & variants after ALL order validations pass (with rollback on race condition)
async function commitStockDecrements(stockDecrements, enforceStock = true) {
  const applied = [];
  for (const dec of stockDecrements) {
    if (dec.vid) {
      const updatedItem = await MenuItem.findOneAndUpdate(
        {
          _id: dec.id,
          variants: { $elemMatch: { vid: dec.vid, stockCount: { $gte: dec.qty } } },
        },
        { $inc: { 'variants.$.stockCount': -dec.qty } },
        { returnDocument: 'after' }
      );
      if (!updatedItem) {
        if (enforceStock) {
          for (const prev of applied) {
            await restoreSingleStockEntry(prev).catch(() => {});
          }
          return { errorCode: 'OUT_OF_STOCK', error: 'Selected size/pack just went out of stock. Please refresh.' };
        }
        continue;
      }
      applied.push(dec);
      const hitVar = (updatedItem.variants || []).find((v) => String(v.vid) === String(dec.vid));
      if (hitVar && hitVar.stockCount !== null && hitVar.stockCount <= 0) {
        const nextVars = (updatedItem.variants || []).map((v) =>
          String(v.vid) === String(dec.vid) ? { ...(v.toObject ? v.toObject() : v), inStock: false, stockCount: 0 } : (v.toObject ? v.toObject() : v)
        );
        const anyAvail = nextVars.some((v) => v.inStock !== false && (v.stockCount === null || v.stockCount === undefined || v.stockCount > 0));
        await MenuItem.updateOne(
          { _id: updatedItem._id },
          { $set: { variants: nextVars, inStock: anyAvail } }
        );
      }
      continue;
    }

    const updatedItem = await MenuItem.findOneAndUpdate(
      { _id: dec.id, stockCount: { $gte: dec.qty } },
      { $inc: { stockCount: -dec.qty } },
      { returnDocument: 'after' }
    );
    if (!updatedItem) {
      if (enforceStock) {
        // Rollback previous decrements in this order
        for (const prev of applied) {
          await restoreSingleStockEntry(prev).catch(() => {});
        }
        return { errorCode: 'OUT_OF_STOCK', error: 'Item just went out of stock. Please refresh.' };
      }
      continue;
    }
    applied.push(dec);
    if (updatedItem.stockCount !== null && updatedItem.stockCount <= 0 && updatedItem.inStock) {
      await MenuItem.updateOne({ _id: updatedItem._id }, { $set: { inStock: false, stockCount: 0 } });
    }
  }
  if (applied.length > 0) invalidatePublicReadCache();
  return { ok: true, applied };
}

// ----------------------------------------------------------------------------
// 4. PUBLIC CUSTOMER API ROUTES
// ----------------------------------------------------------------------------

app.get('/', async (req, res) => {
  const brand = await getBrandConfig().catch(() => ({ brandNameEn: 'HaatLo' }));
  res.json({
    ok: true,
    app: `${brand.brandNameEn} Marketplace API`,
    health: '/api/health',
  });
});

app.get('/api/health', (req, res) => {
  const uptimeSec = Math.round(process.uptime());
  res.json({
    ok: true,
    status: 'running',
    dbConnected: mongoose.connection.readyState === 1,
    uptimeSec,
    startedAt: new Date(Date.now() - uptimeSec * 1000).toISOString(),
    timestamp: new Date().toISOString(),
  });
});

function sanitizePublicMenuItem(doc, shopType = '') {
  if (!doc) return doc;
  const out = { ...doc };
  delete out.makingCost;
  delete out.__v;
  const mainCat = normalizeMainCategory(out.category, shopType);
  out.category = mainCat;
  const fixedDiet = normalizePublicItemDiet(out, mainCat, shopType);
  out.dietType = fixedDiet.dietType;
  out.isVeg = fixedDiet.isVeg;
  if (out.mrpMode !== 'MRP' || !(Number(out.mrpPrice) > 0)) { out.mrpPrice = 0; }
  if (Array.isArray(out.variants) && out.variants.length > 0) {
    out.variants = out.variants.map((v) => {
      const cv = { ...v };
      delete cv.makingCost;
      if (out.mrpMode !== 'MRP' || !(Number(cv.mrpPrice) > 0)) cv.mrpPrice = 0;
      return cv;
    });
  }
  return out;
}

app.get('/api/marketplace', async (req, res) => {
  try {
    const nowMs = Date.now();
    let entry = _publicMarketplaceCache;
    if (!entry || nowMs >= entry.expiresAt) {
      if (!_publicMarketplaceInFlight) {
        _publicMarketplaceInFlight = (async () => {
          const IST_OFFSET_MS = 5.5 * 60 * 60 * 1000;
          const nowIst = new Date(Date.now() + IST_OFFSET_MS);
          const startOfTodayIstInUtc = new Date(
            Date.UTC(nowIst.getUTCFullYear(), nowIst.getUTCMonth(), nowIst.getUTCDate()) - IST_OFFSET_MS
          );

          const [brand, villages, shops, todayOrderCounts] = await Promise.all([
            getBrandConfig(),
            Village.find({ isActive: true }).sort({ sortOrder: 1, nameEn: 1 }).lean(),
            Shop.find({ isApproved: true })
              .select(
                'villageId shopType shopBannerUrl nameHi nameEn slug taglineHi taglineEn isDefault isApproved isOpen deliveryCharge freeDeliveryAbove minOrderAmount packagingCharge handlingFee smallCartFee smallCartThreshold deliveryRadiusKm lat lng gpsAccuracy gpsSource deliveryEtaText openHoursHi openHoursEn fssaiNumber drugLicenseNumber platformFeePerOrder useCustomCustomerBilling useCustomDistanceDelivery customDistanceDelivery useCustomBillingBands customBillingBands customDeliveryFee customPlatformFee walletBalance walletMinLimit createdAt'
              )
              .populate('villageId', 'nameHi nameEn slug district isActive')
              .sort({ isOpen: -1, createdAt: -1 })
              .lean(),
            Order.aggregate([
              { $match: { createdAt: { $gte: startOfTodayIstInUtc }, status: { $ne: 'Cancelled' } } },
              { $group: { _id: '$shopId', count: { $sum: 1 } } },
            ]).catch(() => []),
          ]);

          const todayMap = new Map((todayOrderCounts || []).map((r) => [String(r._id), r.count || 0]));
          const activeVillageIdSet = new Set(villages.map((v) => String(v._id)));
          const fourteenDaysMs = 14 * 24 * 60 * 60 * 1000;
          const nowTs = Date.now();

          const visibleShops = shops
            .filter((s) => s.villageId && activeVillageIdSet.has(String(s.villageId._id || s.villageId)))
            .map((s) => {
              const walletPaused = isShopWalletPaused(s);
              const accepting = Boolean(s.isOpen && s.isApproved && !walletPaused);
              const sIdStr = String(s._id);
              const createdMs = s.createdAt ? new Date(s.createdAt).getTime() : 0;
              const isNewSeller = createdMs > 0 && nowTs - createdMs <= fourteenDaysMs;
              const todayOrders = todayMap.get(sIdStr) || 0;
              return {
                _id: sIdStr,
                slug: s.slug,
                shopType: normalizeShopType(s.shopType),
                shopBannerUrl: s.shopBannerUrl || '',
                lat: s.lat !== null && s.lat !== undefined && Number.isFinite(Number(s.lat)) ? Number(s.lat) : null,
                lng: s.lng !== null && s.lng !== undefined && Number.isFinite(Number(s.lng)) ? Number(s.lng) : null,
                villageId: String(s.villageId._id || s.villageId),
                villageNameHi: s.villageId.nameHi || '',
                villageNameEn: s.villageId.nameEn || '',
                villageSlug: s.villageId.slug || '',
                nameHi: s.nameHi,
                nameEn: s.nameEn,
                taglineHi: s.taglineHi || '',
                taglineEn: s.taglineEn || '',
                isDefault: Boolean(s.isDefault),
                isOpen: accepting,
                isWalletPaused: walletPaused,
                isNewSeller,
                todayOrders,
                deliveryCharge: 0,
                freeDeliveryAbove: 0,
                minOrderAmount: Math.max(0, Number(s.minOrderAmount || 0)),
                packagingCharge: 0, handlingFee: 0, smallCartFee: 0, smallCartThreshold: 0,
                customerPlatformFee: 0, customerPlatformFeeMrp: 0,
                billingBands: getEffectiveBillingBands(s, brand),
                gstEnabled: brand.gstEnabled === true,
                ...getEffectiveDistanceConfig(s, brand),
                useCustomCustomerBilling: Boolean(s.useCustomCustomerBilling),
                useCustomDistanceDelivery: Boolean(s.useCustomDistanceDelivery),
                useCustomBillingBands: Boolean(s.useCustomBillingBands),
                deliveryEtaText: s.deliveryEtaText || '20–35 min',
                openHoursHi: s.openHoursHi || '',
                openHoursEn: s.openHoursEn || '',
                fssaiNumber: s.fssaiNumber || '',
                drugLicenseNumber: s.drugLicenseNumber || '',
              };
            })
            // FAIRNESS ROTATION SORT: Open shops first -> Fewer orders today first -> New sellers boosted!
            .sort((a, b) => {
              if (a.isOpen !== b.isOpen) return a.isOpen ? -1 : 1;
              const scoreA = a.todayOrders - (a.isNewSeller ? 2 : 0);
              const scoreB = b.todayOrders - (b.isNewSeller ? 2 : 0);
              if (scoreA !== scoreB) return scoreA - scoreB;
              return a.nameEn.localeCompare(b.nameEn);
            });

          const shopCountByVillage = new Map();
          const openCountByVillage = new Map();
          for (const s of visibleShops) {
            shopCountByVillage.set(s.villageId, (shopCountByVillage.get(s.villageId) || 0) + 1);
            if (s.isOpen) openCountByVillage.set(s.villageId, (openCountByVillage.get(s.villageId) || 0) + 1);
          }

          const formattedVillages = villages.map((v) => ({
            _id: String(v._id),
            nameHi: v.nameHi,
            nameEn: v.nameEn,
            slug: v.slug,
            district: v.district || '',
            pincode: v.pincode || '',
            shopCount: shopCountByVillage.get(String(v._id)) || 0,
            openShopCount: openCountByVillage.get(String(v._id)) || 0,
          }));

          const defaultShop = visibleShops.find((s) => s.isOpen) || visibleShops[0] || null;
          const payload = {
            brand,
            villages: formattedVillages,
            shops: visibleShops,
            defaultShopId: defaultShop ? defaultShop._id : '',
            defaultVillageId: defaultShop ? defaultShop.villageId : formattedVillages[0]?._id || '',
            summary: {
              totalVillages: formattedVillages.length,
              totalShops: visibleShops.length,
              openShops: visibleShops.filter((s) => s.isOpen).length,
            },
          };
          const jsonStr = JSON.stringify(payload);
          const etag = `"gr-mp-${crypto.createHash('sha1').update(jsonStr).digest('hex').slice(0, 16)}"`;
          const gzipBuf = Buffer.byteLength(jsonStr, 'utf8') >= 1024 ? zlib.gzipSync(jsonStr, { level: 6 }) : null;
          const built = { etag, jsonStr, gzipBuf, expiresAt: Date.now() + PUBLIC_READ_CACHE_TTL_MS };
          _publicMarketplaceCache = built;
          return built;
        })().finally(() => {
          _publicMarketplaceInFlight = null;
        });
      }
      entry = await _publicMarketplaceInFlight;
    }

    res.setHeader('ETag', entry.etag);
    res.setHeader('Cache-Control', 'private, no-cache');
    if (isEtagMatch(req.headers['if-none-match'], entry.etag)) {
      return res.status(304).end();
    }
    const wantsGzip = /\bgzip\b/i.test(String(req.headers['accept-encoding'] || '')) && req.method !== 'HEAD';
    if (wantsGzip && entry.gzipBuf) {
      res.setHeader('Content-Type', 'application/json; charset=utf-8');
      res.setHeader('Content-Encoding', 'gzip');
      res.setHeader('Vary', 'Accept-Encoding');
      res.setHeader('Content-Length', entry.gzipBuf.length);
      return res.send(entry.gzipBuf);
    }
    res.setHeader('Content-Type', 'application/json; charset=utf-8');
    return res.send(entry.jsonStr);
  } catch (err) {
    console.error('GET /api/marketplace error:', err);
    res.status(500).json({ error: 'Failed to load marketplace directory.' });
  }
});

// ============================================================================
// UNIFIED ALL-IN-ONE BAZAAR FEED (Item-First + Fair Round-Robin Shop Rotation!)
// Every poor/new shopkeeper gets equal visibility — no single default shop monopoly!
// ============================================================================
app.get('/api/bazaar', async (req, res) => {
  try {
    const now = new Date();
    const rawVillageId = typeof req.query.villageId === 'string' ? req.query.villageId.trim() : '';
    const cacheKey = rawVillageId && mongoose.Types.ObjectId.isValid(rawVillageId) ? `vil:${rawVillageId}` : 'vil:all';

    let entry = _publicBazaarCacheMap.get(cacheKey);
    if (!entry || now.getTime() >= entry.expiresAt) {
      let pending = _publicBazaarInFlightMap.get(cacheKey);
      if (!pending) {
        pending = (async () => {
          const queryNow = new Date();
          const IST_OFFSET_MS = 5.5 * 60 * 60 * 1000;
          const nowIst = new Date(Date.now() + IST_OFFSET_MS);
          const startOfTodayIstInUtc = new Date(
            Date.UTC(nowIst.getUTCFullYear(), nowIst.getUTCMonth(), nowIst.getUTCDate()) - IST_OFFSET_MS
          );

          const [brand, villages] = await Promise.all([
            getBrandConfig(),
            Village.find({ isActive: true }).sort({ sortOrder: 1, nameEn: 1 }).lean(),
          ]);

          let activeVillage = null;
          if (rawVillageId && mongoose.Types.ObjectId.isValid(rawVillageId)) {
            activeVillage = villages.find((v) => String(v._id) === rawVillageId) || null;
          }
          const activeVillageIds = activeVillage ? [activeVillage._id] : villages.map((v) => v._id);

          const [rawShops, todayOrderCounts, notices, activeSponsoredAds] = await Promise.all([
            Shop.find({ isApproved: true, villageId: { $in: activeVillageIds } })
              .select(
                'villageId shopType shopBannerUrl nameHi nameEn slug taglineHi taglineEn isDefault isApproved isOpen deliveryCharge freeDeliveryAbove minOrderAmount packagingCharge handlingFee smallCartFee smallCartThreshold deliveryRadiusKm lat lng gpsAccuracy gpsSource deliveryEtaText openHoursHi openHoursEn supportPhone upiId fssaiNumber drugLicenseNumber platformFeePerOrder useCustomCustomerBilling useCustomDistanceDelivery customDistanceDelivery useCustomBillingBands customBillingBands customDeliveryFee customPlatformFee walletBalance walletMinLimit createdAt'
              )
              .populate('villageId', 'nameHi nameEn slug district')
              .lean(),
            Order.aggregate([
              { $match: { createdAt: { $gte: startOfTodayIstInUtc }, status: { $ne: 'Cancelled' } } },
              { $group: { _id: '$shopId', count: { $sum: 1 } } },
            ]).catch(() => []),
            CustomerNotice.find({
              isActive: true,
              $or: [{ expiresAt: null }, { expiresAt: { $gt: queryNow } }],
            })
              .select('_id shopId senderRole shopNameHi shopNameEn title body couponCode createdAt expiresAt')
              .sort({ createdAt: -1 })
              .limit(20)
              .lean(),
            AdCampaign.find({ type: 'SPONSORED_PRODUCT', isActive: true, isArchived: false, startAt: { $lte: queryNow }, endAt: { $gt: queryNow } }).select('_id linkedProductId createdAt').sort({ sortOrder: 1, createdAt: 1 }).lean().catch(() => []),
          ]);
          const sponsoredProductCampaignByProduct = new Map((activeSponsoredAds || []).map((ad) => [String(ad.linkedProductId), String(ad._id)]));

          const todayMap = new Map((todayOrderCounts || []).map((r) => [String(r._id), r.count || 0]));
          const fourteenDaysMs = 14 * 24 * 60 * 60 * 1000;
          const nowTs = Date.now();
          const minuteRotationSeed = Math.floor(nowTs / 60000); // Rotates equal-score shops smoothly every minute!

          const formattedShops = rawShops
            .map((s, idx) => {
              const walletPaused = isShopWalletPaused(s);
              const accepting = Boolean(s.isOpen && s.isApproved && !walletPaused);
              const sIdStr = String(s._id);
              const createdMs = s.createdAt ? new Date(s.createdAt).getTime() : 0;
              const isNewSeller = createdMs > 0 && nowTs - createdMs <= fourteenDaysMs;
              const todayOrders = todayMap.get(sIdStr) || 0;
              // Fairness priority: fewer orders today + new-seller boost (-2) + rotating tie-breaker
              const tieHash = (parseInt(sIdStr.slice(-4), 16) + minuteRotationSeed + idx) % 97;
              return {
                _id: sIdStr,
                slug: s.slug,
                shopType: normalizeShopType(s.shopType),
                shopBannerUrl: s.shopBannerUrl || '',
                lat: s.lat !== null && s.lat !== undefined && Number.isFinite(Number(s.lat)) ? Number(s.lat) : null,
                lng: s.lng !== null && s.lng !== undefined && Number.isFinite(Number(s.lng)) ? Number(s.lng) : null,
                villageId: String(s.villageId?._id || s.villageId || ''),
                villageNameHi: s.villageId?.nameHi || '',
                villageNameEn: s.villageId?.nameEn || '',
                nameHi: s.nameHi,
                nameEn: s.nameEn,
                taglineHi: s.taglineHi || '',
                taglineEn: s.taglineEn || '',
                isOpen: accepting,
                isWalletPaused: walletPaused,
                isNewSeller,
                todayOrders,
                deliveryCharge: 0,
                freeDeliveryAbove: 0,
                minOrderAmount: Math.max(0, Number(s.minOrderAmount || 0)),
                packagingCharge: 0, handlingFee: 0, smallCartFee: 0, smallCartThreshold: 0,
                customerPlatformFee: 0, customerPlatformFeeMrp: 0,
                billingBands: getEffectiveBillingBands(s, brand),
                gstEnabled: brand.gstEnabled === true,
                ...getEffectiveDistanceConfig(s, brand),
                useCustomCustomerBilling: Boolean(s.useCustomCustomerBilling),
                useCustomDistanceDelivery: Boolean(s.useCustomDistanceDelivery),
                useCustomBillingBands: Boolean(s.useCustomBillingBands),
                deliveryRadiusKm: s.deliveryRadiusKm ?? null,
                deliveryEtaText: s.deliveryEtaText || '20–35 min',
                openHoursHi: s.openHoursHi || '',
                openHoursEn: s.openHoursEn || '',
                supportPhone: s.supportPhone || '',
                upiId: s.upiId || '',
                fssaiNumber: s.fssaiNumber || '',
                drugLicenseNumber: s.drugLicenseNumber || '',
                _fairRank: (accepting ? 0 : 10000) + (todayOrders - (isNewSeller ? 2 : 0)) * 100 + tieHash,
              };
            })
            .sort((a, b) => a._fairRank - b._fairRank);

          const shopMap = new Map(formattedShops.map((s) => [s._id, s]));
          const shopIds = formattedShops.map((s) => s._id);

          const [rawItems, rawCoupons] = shopIds.length
            ? await Promise.all([
                MenuItem.find({ shopId: { $in: shopIds } })
                  .select('-makingCost -__v')
                  .sort({ isPopular: -1, sortOrder: 1, createdAt: -1 })
                  .lean(),
                Coupon.find({
                  shopId: { $in: shopIds },
                  isActive: true,
                  showOnStorefront: true,
                  $or: [{ expiresAt: null }, { expiresAt: { $gt: queryNow } }],
                })
                  .select('shopId code titleHi titleEn applyTarget discountType discountValue minOrderAmount maxDiscount freeDeliveryIncluded applicableCategories applicableItemIds firstOrderOnly perUserLimit usageLimit usedCount expiresAt')
                  .sort({ minOrderAmount: 1, createdAt: -1 })
                  .lean(),
              ])
            : [[], []];

          // Group items per shop, then INTERLEAVE (Round-Robin) in fairness-sorted shop order!
          // Result: Shop 1's #1 item, Shop 2's #1 item, Shop 3's #1 item... NOBODY gets buried at the bottom!
          const buckets = new Map(formattedShops.map((s) => [s._id, []]));
          for (const rawIt of rawItems) {
            const sid = String(rawIt.shopId || '');
            const sMeta = shopMap.get(sid);
            if (!sMeta) continue;
            const cleanIt = sanitizePublicMenuItem(rawIt, sMeta.shopType);
            buckets.get(sid).push({
              ...cleanIt,
              isSponsored: sponsoredProductCampaignByProduct.has(String(rawIt._id)),
              sponsoredCampaignId: sponsoredProductCampaignByProduct.get(String(rawIt._id)) || "",
              shopId: sid,
              shopSlug: sMeta.slug,
              shopType: sMeta.shopType,
              shopNameHi: sMeta.nameHi,
              shopNameEn: sMeta.nameEn,
              shopIsOpen: sMeta.isOpen,
              shopIsNew: sMeta.isNewSeller,
              shopDeliveryEta: sMeta.deliveryEtaText,
              shopDeliveryCharge: sMeta.deliveryCharge,
              shopFreeDeliveryAbove: sMeta.freeDeliveryAbove,
              shopMinOrderAmount: sMeta.minOrderAmount,
              shopPackagingCharge: sMeta.packagingCharge,
              shopHandlingFee: sMeta.handlingFee,
              shopSmallCartFee: sMeta.smallCartFee,
              shopSmallCartThreshold: sMeta.smallCartThreshold,
              villageId: sMeta.villageId,
              villageNameHi: sMeta.villageNameHi,
              villageNameEn: sMeta.villageNameEn,
            });
          }

          // Put in-stock items ahead of out-of-stock inside each shop's bucket
          for (const arr of buckets.values()) {
            arr.sort((a, b) => (a.inStock === b.inStock ? 0 : a.inStock ? -1 : 1));
          }

          const openShopBuckets = formattedShops.filter((s) => s.isOpen).map((s) => buckets.get(s._id));
          const closedShopBuckets = formattedShops.filter((s) => !s.isOpen).map((s) => buckets.get(s._id));

          const interleavedItems = [];
          const interleaveGroup = (groupArr) => {
            let idx = 0;
            let added = true;
            while (added) {
              added = false;
              for (const b of groupArr) {
                if (idx < b.length) {
                  interleavedItems.push(b[idx]);
                  added = true;
                }
              }
              idx += 1;
            }
          };
          interleaveGroup(openShopBuckets);
          interleaveGroup(closedShopBuckets);
          // Sponsored placements lead the Bazaar grid; preserve the existing fair interleave order within each group.
          interleavedItems.sort((a, b) => Number(Boolean(b.isSponsored)) - Number(Boolean(a.isSponsored)));

          const publicShops = formattedShops.map(({ _fairRank, ...rest }) => rest);
          const coupons = rawCoupons.filter((c) => !c.usageLimit || (c.usedCount || 0) < c.usageLimit);

          let nextExpiryMs = Date.now() + PUBLIC_READ_CACHE_TTL_MS;
          for (const c of coupons) {
            if (c.expiresAt) {
              const exp = new Date(c.expiresAt).getTime();
              if (Number.isFinite(exp) && exp > Date.now() && exp < nextExpiryMs) nextExpiryMs = exp;
            }
          }
          for (const n of notices) {
            if (n.expiresAt) {
              const exp = new Date(n.expiresAt).getTime();
              if (Number.isFinite(exp) && exp > Date.now() && exp < nextExpiryMs) nextExpiryMs = exp;
            }
          }

          const stableBody = {
            brand,
            activeVillageId: activeVillage ? String(activeVillage._id) : '',
            villages: villages.map((v) => ({
              _id: String(v._id),
              nameHi: v.nameHi,
              nameEn: v.nameEn,
              slug: v.slug,
              district: v.district || '',
              pincode: v.pincode || '',
            })),
            shops: publicShops,
            items: interleavedItems,
            coupons,
            notices,
            summary: {
              totalVillages: villages.length,
              totalShops: publicShops.length,
              openShops: publicShops.filter((s) => s.isOpen).length,
              totalItems: interleavedItems.length,
            },
          };

          const stableStr = JSON.stringify(stableBody);
          const etag = `"gr-bz-${crypto.createHash('sha1').update(stableStr).digest('hex').slice(0, 16)}"`;
          const built = {
            etag,
            stableJsonTail: stableStr.slice(1),
            lastBuiltSecond: '',
            cachedFullJsonStr: '',
            cachedGzipBuf: null,
            expiresAt: nextExpiryMs,
          };
          if (_publicBazaarCacheMap.size >= 40 && !_publicBazaarCacheMap.has(cacheKey)) {
            const oldestKey = _publicBazaarCacheMap.keys().next().value;
            if (oldestKey !== undefined) _publicBazaarCacheMap.delete(oldestKey);
          }
          _publicBazaarCacheMap.set(cacheKey, built);
          return built;
        })().finally(() => {
          _publicBazaarInFlightMap.delete(cacheKey);
        });
        _publicBazaarInFlightMap.set(cacheKey, pending);
      }
      entry = await pending;
    }

    res.setHeader('ETag', entry.etag);
    res.setHeader('Cache-Control', 'private, no-cache');
    if (isEtagMatch(req.headers['if-none-match'], entry.etag)) {
      return res.status(304).end();
    }

    const nowSecKey = now.toISOString().slice(0, 19);
    if (entry.lastBuiltSecond !== nowSecKey || !entry.cachedFullJsonStr) {
      const fullStr = `{"serverNow":${JSON.stringify(now.toISOString())},${entry.stableJsonTail}`;
      entry.lastBuiltSecond = nowSecKey;
      entry.cachedFullJsonStr = fullStr;
      entry.cachedGzipBuf = Buffer.byteLength(fullStr, 'utf8') >= 1024 ? zlib.gzipSync(fullStr, { level: 6 }) : null;
    }

    const wantsGzip = /\bgzip\b/i.test(String(req.headers['accept-encoding'] || '')) && req.method !== 'HEAD';
    if (wantsGzip && entry.cachedGzipBuf) {
      res.setHeader('Content-Type', 'application/json; charset=utf-8');
      res.setHeader('Content-Encoding', 'gzip');
      res.setHeader('Vary', 'Accept-Encoding');
      res.setHeader('Content-Length', entry.cachedGzipBuf.length);
      return res.send(entry.cachedGzipBuf);
    }
    res.setHeader('Content-Type', 'application/json; charset=utf-8');
    return res.send(entry.cachedFullJsonStr);
  } catch (err) {
    console.error('GET /api/bazaar error:', err);
    res.status(500).json({ error: 'Failed to load bazaar feed.' });
  }
});

app.get('/api/store', async (req, res) => {
  try {
    const now = new Date();
    const rawShopId = typeof req.query.shopId === 'string' ? req.query.shopId.trim() : '';
    const rawShopSlug = typeof req.query.shop === 'string' ? req.query.shop.trim().toLowerCase() : '';
    const cacheKey = rawShopId ? `id:${rawShopId}` : rawShopSlug ? `slug:${rawShopSlug}` : 'default';

    let entry = _publicStoreCacheMap.get(cacheKey);
    if (!entry || now.getTime() >= entry.expiresAt) {
      let pending = _publicStoreInFlightMap.get(cacheKey);
      if (!pending) {
        pending = (async () => {
          const queryNow = new Date();
          const shop = await resolvePublicShop({
            shopId: rawShopId || undefined,
            shopSlug: rawShopSlug || undefined,
          });
          if (!shop) return null;

          const [brand, rawMenu, rawCoupons, notices, totalVillages, totalShops] = await Promise.all([
            getBrandConfig(),
            MenuItem.find({ shopId: shop._id }).select('-makingCost -__v').sort({ sortOrder: 1, createdAt: 1 }).lean(),
            Coupon.find({
              shopId: shop._id,
              isActive: true,
              showOnStorefront: true,
              $or: [{ expiresAt: null }, { expiresAt: { $gt: queryNow } }],
            })
              .select('shopId code titleHi titleEn applyTarget discountType discountValue minOrderAmount maxDiscount freeDeliveryIncluded applicableCategories applicableItemIds firstOrderOnly perUserLimit usageLimit usedCount expiresAt')
              .sort({ minOrderAmount: 1, createdAt: -1 })
              .lean(),
            CustomerNotice.find({
              isActive: true,
              $and: [
                { $or: [{ shopId: shop._id }, { shopId: null }] },
                { $or: [{ expiresAt: null }, { expiresAt: { $gt: queryNow } }] },
              ],
            })
              .select('_id shopId senderRole shopNameHi shopNameEn title body couponCode createdAt expiresAt')
              .sort({ createdAt: -1 })
              .limit(20)
              .lean(),
            Village.countDocuments({ isActive: true }),
            Shop.countDocuments({ isApproved: true }),
          ]);

          const settings = mapShopToStoreSettings(shop, shop.villageId, brand);
          const menu = rawMenu.map((m) => sanitizePublicMenuItem(m, settings.shopType));

          const coupons = rawCoupons.filter((c) => !c.usageLimit || (c.usedCount || 0) < c.usageLimit);
          let nextExpiryMs = Date.now() + PUBLIC_READ_CACHE_TTL_MS;
          for (const c of coupons) {
            if (c.expiresAt) {
              const exp = new Date(c.expiresAt).getTime();
              if (Number.isFinite(exp) && exp > Date.now() && exp < nextExpiryMs) nextExpiryMs = exp;
            }
          }
          for (const n of notices) {
            if (n.expiresAt) {
              const exp = new Date(n.expiresAt).getTime();
              if (Number.isFinite(exp) && exp > Date.now() && exp < nextExpiryMs) nextExpiryMs = exp;
            }
          }

          const stableBody = {
            settings,
            marketplaceMeta: { totalVillages, totalShops },
            menu,
            coupons,
            notices,
          };
          const stableStr = JSON.stringify(stableBody);
          const storeEtag = `"gr-st-${crypto.createHash('sha1').update(stableStr).digest('hex').slice(0, 16)}"`;
          // Strip leading '{' so we can prepend {"serverNow":"...", in O(1) without re-serializing stableBody!
          const stableJsonTail = stableStr.slice(1);
          const built = {
            shopIdStr: String(shop._id),
            etag: storeEtag,
            stableJsonTail,
            lastBuiltSecond: '',
            cachedFullJsonStr: '',
            cachedGzipBuf: null,
            expiresAt: nextExpiryMs,
          };
          if (_publicStoreCacheMap.size >= PUBLIC_STORE_CACHE_MAX_KEYS && !_publicStoreCacheMap.has(cacheKey)) {
            const oldestKey = _publicStoreCacheMap.keys().next().value;
            if (oldestKey !== undefined) _publicStoreCacheMap.delete(oldestKey);
          }
          _publicStoreCacheMap.set(cacheKey, built);
          return built;
        })().finally(() => {
          _publicStoreInFlightMap.delete(cacheKey);
        });
        _publicStoreInFlightMap.set(cacheKey, pending);
      }
      entry = await pending;
    }

    if (!entry) {
      return res.status(404).json({ error: 'Shop not found.' });
    }

    res.setHeader('ETag', entry.etag);
    res.setHeader('Cache-Control', 'private, no-cache');
    if (isEtagMatch(req.headers['if-none-match'], entry.etag)) {
      return res.status(304).end();
    }

    const nowSecKey = now.toISOString().slice(0, 19); // 1-second resolution reuses gzip buffer across 1000s of concurrent hits!
    if (entry.lastBuiltSecond !== nowSecKey || !entry.cachedFullJsonStr) {
      const fullStr = `{"serverNow":${JSON.stringify(now.toISOString())},${entry.stableJsonTail}`;
      entry.lastBuiltSecond = nowSecKey;
      entry.cachedFullJsonStr = fullStr;
      entry.cachedGzipBuf = Buffer.byteLength(fullStr, 'utf8') >= 1024 ? zlib.gzipSync(fullStr, { level: 6 }) : null;
    }

    const wantsGzip = /\bgzip\b/i.test(String(req.headers['accept-encoding'] || '')) && req.method !== 'HEAD';
    if (wantsGzip && entry.cachedGzipBuf) {
      res.setHeader('Content-Type', 'application/json; charset=utf-8');
      res.setHeader('Content-Encoding', 'gzip');
      res.setHeader('Vary', 'Accept-Encoding');
      res.setHeader('Content-Length', entry.cachedGzipBuf.length);
      return res.send(entry.cachedGzipBuf);
    }
    res.setHeader('Content-Type', 'application/json; charset=utf-8');
    return res.send(entry.cachedFullJsonStr);
  } catch (err) {
    console.error('GET /api/store error:', err);
    res.status(500).json({ error: 'Failed to load store data.' });
  }
});

app.post('/api/coupons/validate', couponValidateLimiter, async (req, res) => {
  try {
    const { code, phone, items, shopId, shopSlug } = req.body || {};
    const shop = await resolvePublicShop({ shopId, shopSlug });
    if (!shop) return res.status(404).json({ code: 'SHOP_NOT_FOUND', error: 'दुकान नहीं मिली।' });
    const billingBrand = await getBrandConfig();
    const effectiveDistanceConfig = getEffectiveDistanceConfig(shop, billingBrand);
    const effectiveBillingBands = getEffectiveBillingBands(shop, billingBrand);
    const settings = {
      ...mapShopToStoreSettings(shop, shop.villageId, billingBrand),
      billingBands: effectiveBillingBands,
      gstEnabled: billingBrand.gstEnabled === true,
    };
    if (!Array.isArray(items) || items.length === 0) {
      return res.status(400).json({ code: 'EMPTY_CART', error: 'Add items from this shop before validating its coupon.' });
    }
    const itemRes = await prepareOrderItems(items, false, shop._id);
    if (itemRes.error) {
      return res.status(400).json({ code: itemRes.errorCode || 'INVALID_ITEM', error: itemRes.error });
    }
    // Never trust a client-supplied subtotal or item IDs when deciding coupon eligibility.
    const numSub = itemRes.subtotal;
    const cartLines = itemRes.orderItems;
    const allowMissingBillingBand =
      shop.useCustomCustomerBilling !== true &&
      effectiveDistanceConfig.distanceDeliveryEnabled === true &&
      Array.isArray(effectiveDistanceConfig.distanceSlabs) &&
      effectiveDistanceConfig.distanceSlabs.length > 0;
    const result = await evaluateCouponAndTotals(numSub, settings, code, phone || '', cartLines, shop._id, { allowMissingBillingBand });
    if (result.error) {
      return res.status(400).json({ code: result.errorCode, error: result.error, minOrderAmount: result.minOrderAmount });
    }
    if (!result.appliedCoupon) {
      // No coupon code supplied (or nothing applicable) — never crash on a null coupon.
      return res.status(400).json({ code: 'INVALID_COUPON', error: 'Please enter a coupon code.' });
    }
    res.json({
      valid: true,
      code: result.couponCode,
      shopId: String(result.appliedCoupon.shopId || shop._id),
      titleHi: result.appliedCoupon.titleHi || '',
      titleEn: result.appliedCoupon.titleEn || '',
      applyTarget: result.appliedCoupon.applyTarget || (result.appliedCoupon.discountType === 'FREE_DELIVERY' ? 'FREE_DELIVERY' : 'ITEMS'),
      discountAmount: result.discountAmount,
      discountValue: result.appliedCoupon.discountValue,
      maxDiscount: result.appliedCoupon.maxDiscount || 0,
      minOrderAmount: result.appliedCoupon.minOrderAmount || 0,
      freeDeliveryIncluded: Boolean(result.appliedCoupon.freeDeliveryIncluded || result.appliedCoupon.discountType === 'FREE_DELIVERY' || result.appliedCoupon.applyTarget === 'BOTH'),
      applicableCategories: result.appliedCoupon.applicableCategories || [],
      applicableItemIds: result.appliedCoupon.applicableItemIds || [],
      firstOrderOnly: Boolean(result.appliedCoupon.firstOrderOnly),
      perUserLimit: result.appliedCoupon.perUserLimit || 0,
      usageLimit: result.appliedCoupon.usageLimit || 0,
      usedCount: result.appliedCoupon.usedCount || 0,
      expiresAt: result.appliedCoupon.expiresAt || null,
      serverNow: new Date().toISOString(),
      packagingCharge: result.packagingCharge || 0,
      handlingFee: result.handlingFee || 0,
      smallCartFee: result.smallCartFee || 0,
      customerPlatformFee: result.customerPlatformFee || 0,
      customerPlatformFeeMrp: result.customerPlatformFeeMrp || 0,
      deliveryCharge: result.deliveryCharge,
      freeDeliveryWaived: result.freeDeliveryWaived === true,
      totalAmount: result.totalAmount,
      discountType: result.appliedCoupon.discountType,
    });
  } catch (err) {
    console.error('POST /api/coupons/validate error:', err);
    res.status(500).json({ error: 'Failed to validate coupon.' });
  }
});

app.post('/api/orders', orderCreateIpSafetyLimiter, orderCreateLimiter, async (req, res) => {
  let claimedCouponId = null;
  let committedStockDecrements = [];
  try {
    const { customerName, phone, address, customerNote, gpsLocation, savedAddressId, useLastDeliveredLocation, saveAddressLabel, items, couponCode, clientOrderId, shopId, shopSlug, customerPin, expectedTotalAmount, distanceQuote: clientDistanceQuote } = req.body || {};
    const shop = await resolvePublicShop({ shopId, shopSlug });
    if (!shop) return res.status(404).json({ code: 'SHOP_NOT_FOUND', error: 'दुकान नहीं मिली।' });
    const rawTip = req.body?.riderTip;
    if (rawTip !== undefined && rawTip !== null && (typeof rawTip !== 'number' || !Number.isFinite(rawTip) || rawTip < 0 || rawTip > 500)) {
      return res.status(400).json({ error: 'राइडर टिप ₹0 से ₹500 के बीच होनी चाहिए।' });
    }
    const riderTip = rawTip === undefined || rawTip === null ? 0 : Math.floor(rawTip);

    const cleanClientOrderId =
      typeof clientOrderId === 'string' && /^[a-zA-Z0-9_-]{8,80}$/.test(clientOrderId.trim())
        ? clientOrderId.trim()
        : undefined;

    if (cleanClientOrderId) {
      const existingByClientId = await Order.findOne({ clientOrderId: cleanClientOrderId }).select('+deliveryCodeEnc').lean();
      if (existingByClientId) {
        // A clientOrderId is an idempotency key, not an authentication secret.
        const dupPhone = normalizeIndianPhone(phone || '');
        const dupSession = await getVerifiedPinSessionPhone(req);
        const dupAccountCheck = await CustomerAccount.findOne({ $or: [{ phone: existingByClientId.phone }, { secondaryPhone: existingByClientId.phone }] }).lean();
        const dupPin = normalizeCustomerPin(customerPin);
        const dupCustomerSession = await getVerifiedCustomerSession(req);
        const dupHasSession = Boolean(dupAccountCheck && dupCustomerSession && dupCustomerSession.phone === dupAccountCheck.phone && dupCustomerSession.allowedPhones.includes(existingByClientId.phone));
        const dupHasOrderToken = hasValidOrderToken(existingByClientId, extractOrderTokenSet(req));
        let dupHasPin = false;
        if (!dupHasSession && dupAccountCheck && dupAccountCheck.pinHash && dupPin) {
          if (dupAccountCheck.lockedUntil && new Date(dupAccountCheck.lockedUntil) > new Date()) {
            return res.status(429).json({ code: 'PIN_LOCKED', error: 'PIN temporarily locked.' });
          }
          dupHasPin = verifyCustomerPin(dupPin, dupAccountCheck.pinHash);
          if (!dupHasPin) {
            const fail = await recordPinFailure(dupAccountCheck);
            return res.status(fail.lockedUntil && new Date(fail.lockedUntil) > new Date() ? 429 : 403)
              .json({ code: fail.lockedUntil && new Date(fail.lockedUntil) > new Date() ? 'PIN_LOCKED' : 'PIN_MISMATCH', error: 'PIN verification failed.' });
          }
        }
        if (dupPhone !== existingByClientId.phone || !(dupHasSession || dupHasPin || (!dupAccountCheck && dupHasOrderToken))) {
          return res.status(403).json({ code: 'PIN_REQUIRED', error: 'Verify the customer PIN to recover this order.' });
        }
        let duplicatePinSession = dupHasPin ? createCustomerPinSessionToken(existingByClientId.phone, dupAccountCheck.pinHash) : '';
        try {
          if (dupSession === existingByClientId.phone) {
            const dupAccount = await CustomerAccount.findOne({ phone: existingByClientId.phone }).select('pinHash').lean();
            if (dupAccount && dupAccount.pinHash) {
              duplicatePinSession = createCustomerPinSessionToken(existingByClientId.phone, dupAccount.pinHash);
            }
          }
        } catch {}
        return res.status(200).json({
          message: 'Order already placed!',
          duplicatePrevented: true,
          customerPinSession: duplicatePinSession,
          serverNow: new Date().toISOString(),
          order: {
            orderNumber: existingByClientId.orderNumber,
            accessToken: existingByClientId.accessToken || '',
            shopId: existingByClientId.shopId ? String(existingByClientId.shopId) : '',
            shopNameHi: existingByClientId.shopNameHi || '',
            shopNameEn: existingByClientId.shopNameEn || '',
            villageNameHi: existingByClientId.villageNameHi || '',
            villageNameEn: existingByClientId.villageNameEn || '',
            customerName: existingByClientId.customerName,
            phone: existingByClientId.phone,
            address: existingByClientId.address,
            deliveryCode: !['Delivered', 'Cancelled'].includes(existingByClientId.status) && existingByClientId.deliveryCodeRequired && existingByClientId.deliveryCodeEnc
              ? decryptCustomerPinForAdmin(existingByClientId.deliveryCodeEnc)
              : '',
            gpsLocation: existingByClientId.gpsLocation || { lat: null, lng: null, mapLink: '', accuracy: null, pinAdjusted: false },
            status: existingByClientId.status,
            subtotal: existingByClientId.subtotal,
            discountAmount: existingByClientId.discountAmount,
            couponCode: existingByClientId.couponCode,
            packagingCharge: existingByClientId.packagingCharge || 0,
            handlingFee: existingByClientId.handlingFee || 0,
            smallCartFee: existingByClientId.smallCartFee || 0,
            customerPlatformFee: existingByClientId.customerPlatformFee || 0,
            customerPlatformFeeMrp: existingByClientId.customerPlatformFeeMrp || 0,
            deliveryCharge: existingByClientId.deliveryCharge,
            riderTip: existingByClientId.riderTip || 0,
            totalAmount: existingByClientId.totalAmount,
            billingBandId: existingByClientId.billingBandId || '',
            feeBreakdown: existingByClientId.feeBreakdown || [],
            paymentMethod: existingByClientId.paymentMethod,
            items: (existingByClientId.items || []).map((it) => ({
              nameHi: it.nameHi,
              nameEn: it.nameEn,
              quantity: it.quantity,
              sellingPrice: it.sellingPrice,
            })),
            cancelDeadlineAt: existingByClientId.cancelDeadlineAt,
            createdAt: existingByClientId.createdAt,
          },
        });
      }
    }

    if (!shop.isApproved) {
      return res.status(400).json({
        code: 'SHOP_CLOSED',
        error: 'यह दुकान अभी ऑनलाइन ऑर्डर नहीं ले रही है। कृपया कोई दूसरी दुकान चुनें।',
      });
    }
    if (isShopWalletPaused(shop)) {
      return res.status(400).json({
        code: 'SHOP_CLOSED',
        error: 'इस दुकान ने ऑनलाइन ऑर्डर अस्थायी रूप से रोक रखे हैं। कृपया बाद में फिर कोशिश करें।',
      });
    }
    const billingBrand = await getBrandConfig();
    const effectiveDistanceConfig = getEffectiveDistanceConfig(shop, billingBrand, true);
    const effectiveBillingBands = getEffectiveBillingBands(shop, billingBrand);
    const settings = {
      ...mapShopToStoreSettings(shop, shop.villageId, billingBrand),
      billingBands: effectiveBillingBands,
      gstEnabled: billingBrand.gstEnabled === true,
    };
    if (!settings.isOpen) {
      return res.status(400).json({
        code: 'SHOP_CLOSED',
        error: 'यह दुकान अभी बंद है। कृपया खुलने के समय पर ऑर्डर करें।',
      });
    }

    const cleanName = typeof customerName === 'string' ? customerName.trim() : '';
    const cleanPhone = normalizeIndianPhone(phone);
    const cleanAddress = typeof address === 'string' ? address.trim() : '';
    const cleanNote = typeof customerNote === 'string' ? customerNote.trim().slice(0, 200) : '';

    if (cleanName.length < 2) {
      return res.status(400).json({ code: 'INVALID_NAME', error: 'कृपया अपना सही नाम लिखें।' });
    }
    if (!cleanPhone) {
      return res.status(400).json({ code: 'INVALID_PHONE', error: 'कृपया 10 अंकों का सही मोबाइल नंबर दर्ज करें।' });
    }
    if (cleanAddress.length < 4) {
      return res.status(400).json({ code: 'INVALID_ADDRESS', error: 'कृपया अपना मोहल्ला, गली या पास की पहचान लिखें।' });
    }

    const nowBlockCheck = new Date();
    const isBlocked = await BlockedNumber.findOne({
      phone: cleanPhone,
      $or: [{ shopId: null }, { shopId: shop._id }],
    }).lean();
    if (isBlocked) {
      if (isBlocked.expiresAt && new Date(isBlocked.expiresAt) <= nowBlockCheck) {
        await BlockedNumber.deleteOne({ _id: isBlocked._id }).catch(() => {});
      } else {
        return res.status(403).json({
          code: 'PHONE_BLOCKED',
          error: 'इस मोबाइल नंबर से ऑनलाइन ऑर्डर करना बंद (Block) किया गया है। सहायता के लिए दुकानदार से संपर्क करें।',
        });
      }
    }

    // Anti-Fake Incognito Shield: Block spamming multiple unaccepted Pending orders from same phone
    const existingPendingSameShop = await Order.countDocuments({
      shopId: shop._id,
      phone: cleanPhone,
      status: 'Pending',
      createdAt: { $gte: new Date(Date.now() - 45 * 60 * 1000) },
    });
    if (existingPendingSameShop >= 2) {
      return res.status(429).json({
        code: 'PENDING_ORDER_LIMIT',
        error: 'आपके 2 ऑर्डर पहले से दुकान की मंज़ूरी (Pending) में हैं। कृपया उनके स्वीकार होने की प्रतीक्षा करें।',
      });
    }

    // Google/password accounts require a verified server-issued customer session; legacy PIN accounts are supported during migration.
    const cleanPin = normalizeCustomerPin(customerPin);
    const pinSessionPhone = await getVerifiedPinSessionPhone(req);
    const customerSession = await getVerifiedCustomerSession(req);
    const existingPinAccount = await CustomerAccount.findOne({ $or: [{ phone: cleanPhone }, { secondaryPhone: cleanPhone }] }).lean();
    const customerOwnsCheckoutPhone = Boolean(existingPinAccount && customerSession && customerSession.phone === existingPinAccount.phone && customerSession.allowedPhones.includes(cleanPhone));
    let customerPinSessionToken = '';
    if (existingPinAccount && (existingPinAccount.googleSub || existingPinAccount.passwordHash)) {
      if (!customerOwnsCheckoutPhone) return res.status(401).json({ code: 'CUSTOMER_LOGIN_REQUIRED', error: 'ऑर्डर करने से पहले खाते में लॉगिन करें और रजिस्टर्ड मोबाइल नंबर चुनें।' });
    } else if (existingPinAccount && existingPinAccount.pinHash) {
      if (existingPinAccount.lockedUntil && new Date(existingPinAccount.lockedUntil) > new Date()) return res.status(429).json({ code: 'PIN_LOCKED', error: 'पुराना पासकोड अस्थायी रूप से लॉक है।' });
      const pinOk = cleanPin ? verifyCustomerPin(cleanPin, existingPinAccount.pinHash) : false;
      if (!pinOk && pinSessionPhone !== existingPinAccount.phone) {
        if (cleanPin) await recordPinFailure(existingPinAccount);
        return res.status(403).json({ code: cleanPin ? 'PIN_MISMATCH' : 'PIN_REQUIRED', error: cleanPin ? 'पुराना पासकोड गलत है।' : 'पुराने अकाउंट को एक बार सत्यापित करें।' });
      }
      if (pinOk) {
        await CustomerAccount.updateOne({ _id: existingPinAccount._id }, { $set: { failedAttempts: 0, lockedUntil: null, lastVerifiedAt: new Date() } });
        customerPinSessionToken = createCustomerPinSessionToken(existingPinAccount.phone, existingPinAccount.pinHash);
      }
    } else {
      return res.status(401).json({ code: 'GOOGLE_LOGIN_REQUIRED', error: 'ऑर्डर करने से पहले Google से लॉगिन करके अकाउंट सेट करें।' });
    }

    let gpsForValidation = gpsLocation;
    if (savedAddressId || useLastDeliveredLocation === true) {
      if (!customerOwnsCheckoutPhone) return res.status(401).json({ code: 'CUSTOMER_LOGIN_REQUIRED', error: 'सेव लोकेशन चुनने के लिए लॉगिन करें।' });
      let trustedGps = null;
      if (savedAddressId) {
        const owner = await CustomerAccount.findOne({ phone: customerSession.phone }).select('savedAddresses').lean();
        const saved = (owner?.savedAddresses || []).find((a) => String(a._id) === String(savedAddressId));
        if (!saved) return res.status(403).json({ code: 'SAVED_ADDRESS_NOT_OWNED', error: 'यह सेव किया गया पता आपके अकाउंट का नहीं है।' });
        trustedGps = { lat: saved.lat, lng: saved.lng, accuracy: 10, mapLink: `https://maps.google.com/?q=${saved.lat},${saved.lng}`, lockedAt: Date.now() };
      } else {
        const lastDelivered = await Order.findOne({ phone: cleanPhone, status: 'Delivered' }).sort({ createdAt: -1 }).select('gpsLocation').lean();
        if (!lastDelivered?.gpsLocation || !Number.isFinite(Number(lastDelivered.gpsLocation.lat)) || !Number.isFinite(Number(lastDelivered.gpsLocation.lng))) return res.status(400).json({ code: 'DELIVERED_LOCATION_MISSING', error: 'पुराने डिलीवर ऑर्डर की लोकेशन उपलब्ध नहीं है; नई लोकेशन चुनें।' });
        trustedGps = { lat: lastDelivered.gpsLocation.lat, lng: lastDelivered.gpsLocation.lng, accuracy: 10, mapLink: lastDelivered.gpsLocation.mapLink || `https://maps.google.com/?q=${lastDelivered.gpsLocation.lat},${lastDelivered.gpsLocation.lng}`, lockedAt: Date.now() };
      }
      gpsForValidation = trustedGps;
    }
    const gpsCheck = validateOrderGps(gpsForValidation);
    if (!gpsCheck.ok) return res.status(400).json({ code: 'GPS_REQUIRED', error: gpsCheck.error });
    const shopVillageId = String(shop.villageId?._id || shop.villageId || '');
    const requestedDeliveryVillageId = req.body?.deliveryVillageId ? String(req.body.deliveryVillageId) : '';
    if (requestedDeliveryVillageId && !mongoose.Types.ObjectId.isValid(requestedDeliveryVillageId)) {
      return res.status(400).json({ code: 'SERVICE_AREA_INVALID', error: 'कृपया डिलीवरी के लिए उपलब्ध क्षेत्र चुनें।' });
    }
    if (requestedDeliveryVillageId && requestedDeliveryVillageId !== shopVillageId) {
      const selectedVillage = await Village.findById(requestedDeliveryVillageId).select('nameHi nameEn').lean();
      if (selectedVillage) {
        const selectedVillageName = selectedVillage.nameHi || selectedVillage.nameEn;
        const shopVillageName = shop.villageId?.nameHi || shop.villageId?.nameEn || 'दुकान का क्षेत्र';
        return res.status(400).json({ code: 'SERVICE_AREA_INVALID', error: `आप जिस दुकान से सामान ले रहे हैं वह दुकान ${shopVillageName} क्षेत्र के अंदर है, जबकि आपने ${selectedVillageName} क्षेत्र चुना है।` });
      }
      return res.status(400).json({ code: 'SERVICE_AREA_INVALID', error: 'कृपया डिलीवरी के लिए उपलब्ध क्षेत्र चुनें।' });
    }
    const geoVillage = shop.villageId;
    let deliveryAreaDistanceMeters = null;
    if (geoVillage && !geoVillage.isActive) {
      return res.status(400).json({ code: 'SERVICE_AREA_INVALID', error: 'जल्द ही आपके क्षेत्र में डिलीवरी सेवा शुरू होगी।' });
    }
    if (geoVillage && geoVillage.centerLat == null && geoVillage.centerLng == null) { /* legacy village without a configured center */ }
    else if (geoVillage && geoVillage.centerLat != null && geoVillage.centerLng != null && Number.isFinite(Number(geoVillage.centerLat)) && Number.isFinite(Number(geoVillage.centerLng))) {
      deliveryAreaDistanceMeters = haversineDistanceMeters(Number(gpsForValidation.lat), Number(gpsForValidation.lng), Number(geoVillage.centerLat), Number(geoVillage.centerLng));
      const serviceRadiusKm = Number(geoVillage.serviceRadiusKm || 4);
      if (!Number.isFinite(deliveryAreaDistanceMeters) || deliveryAreaDistanceMeters > serviceRadiusKm * 1000) return res.status(400).json({ code: 'OUTSIDE_SERVICE_AREA', error: `माफ़ करें, आपकी लोकेशन चुने गए सेवा क्षेत्र के दायरे (${serviceRadiusKm} km) से बाहर है।` });
    }
    if (validGpsPair(shop.lat, shop.lng) && validGpsPair(gpsForValidation?.lat, gpsForValidation?.lng)) {
      const straightShopMeters = haversineDistanceMeters(Number(shop.lat), Number(shop.lng), Number(gpsForValidation.lat), Number(gpsForValidation.lng));
      const radiusKm = Number(shop.deliveryRadiusKm);
      if (Number.isFinite(radiusKm) && radiusKm > 0 && straightShopMeters > radiusKm * 1000) return res.status(400).json({ code: 'OUTSIDE_SHOP_RADIUS', error: `माफ़ करें, आपकी लोकेशन इस दुकान के डिलीवरी दायरे (${radiusKm} km) से बाहर है।` });
    }

    const itemResult = await prepareOrderItems(items, true, shop._id);
    if (itemResult.error) {
      return res.status(400).json({
        code: itemResult.errorCode,
        error: itemResult.error,
        itemNameEn: itemResult.itemNameEn,
        itemNameHi: itemResult.itemNameHi,
      });
    }

    const { orderItems, subtotal, totalMakingCost, stockDecrements } = itemResult;
    const minOrderRequired = Math.max(0, Number(settings.minOrderAmount || 0));
    if (subtotal < minOrderRequired) {
      const missing = Math.max(0, minOrderRequired - subtotal);
      return res.status(400).json({
        code: 'MIN_ORDER_NOT_MET',
        error: `इस दुकान का न्यूनतम ऑर्डर ₹${minOrderRequired} है। कृपया ₹${missing} का सामान और जोड़ें।`,
        minOrderAmount: minOrderRequired,
        subtotal,
      });
    }

    const distanceQuote = getDistanceDeliveryQuote(shop, gpsCheck.clean, effectiveDistanceConfig, subtotal);
    if (distanceQuote.error) return res.status(400).json({ code: distanceQuote.code, error: distanceQuote.error, distanceKm: distanceQuote.distanceKm, minOrderAmount: distanceQuote.minOrderAmount });
    const pricing = await evaluateCouponAndTotals(subtotal, { ...settings, billingBands: effectiveBillingBands, gstEnabled: billingBrand.gstEnabled === true }, couponCode, cleanPhone, orderItems, shop._id, { allowMissingBillingBand: distanceQuote.active && !distanceQuote.error });
    if (pricing.error) {
      return res.status(400).json({ code: pricing.errorCode, error: pricing.error });
    }
    const orderPlatformFee = calculateShopOrderPlatformFee(shop, Math.max(0, subtotal - Number(pricing.discountAmount || 0)));
    if (distanceQuote.active) {
      if (!compareClientDistanceQuote(clientDistanceQuote, distanceQuote)) return res.status(409).json({ code: 'DISTANCE_QUOTE_CHANGED', error: 'दूरी शुल्क अपडेट हुए हैं; checkout का बिल फिर से जाँचें।' });
      const priorPlatform = Number(pricing.customerPlatformFee || 0);
      const priorDelivery = Number(pricing.deliveryCharge || 0);
      pricing.customerPlatformFee = distanceQuote.platformFee;
      pricing.customerPlatformFeeMrp = distanceQuote.platformFee;
      pricing.baseDeliveryCharge = pricing.freeDeliveryWaived ? 0 : distanceQuote.customerDeliveryFee;
      pricing.deliveryCharge = pricing.freeDeliveryWaived ? 0 : distanceQuote.deliveryCharge;
      pricing.feeBreakdown = (pricing.feeBreakdown || []).filter((fee) => !['platform', 'deliveryPartner', 'fuelSurcharge', 'surgeAmount'].includes(fee.key)).map((fee) => {
        if (fee.key === 'handling') return { ...fee, labelHi: 'हैंडलिंग शुल्क (ऑर्डर-राशि नियम अनुसार)', labelEn: 'Handling fee (order-amount rules)' };
        if (fee.key === 'packaging') return { ...fee, labelHi: 'पैकिंग शुल्क (ऑर्डर-राशि नियम अनुसार)', labelEn: 'Packaging fee (order-amount rules)' };
        return fee;
      });
      pricing.feeBreakdown.push({ key: 'platform', amount: distanceQuote.platformFee, labelHi: 'प्लेटफ़ॉर्म शुल्क', labelEn: 'Platform fee' });
      if (!pricing.freeDeliveryWaived) {
        pricing.feeBreakdown.push({ key: 'deliveryPartner', amount: distanceQuote.customerDeliveryFee, labelHi: 'डिलीवरी शुल्क', labelEn: 'Delivery fee' });
        if (distanceQuote.fuelSurcharge > 0) pricing.feeBreakdown.push({ key: 'fuelSurcharge', amount: distanceQuote.fuelSurcharge, labelHi: 'ईंधन सरचार्ज', labelEn: 'Fuel surcharge' });
        if (distanceQuote.surgeAmount > 0) pricing.feeBreakdown.push({ key: 'surgeAmount', amount: distanceQuote.surgeAmount, labelHi: 'बारिश/रात शुल्क', labelEn: 'Rain/night surcharge' });
      }
      pricing.totalAmount = roundMoney(Number(pricing.totalAmount || 0) - priorPlatform - priorDelivery + distanceQuote.platformFee + (pricing.freeDeliveryWaived ? 0 : distanceQuote.deliveryCharge));
      recomputeGstOnFeeChange(pricing, subtotal, Number(pricing.discountAmount || 0), settings);
    }
    // The browser quote is never used to compute the bill; the optional tip is added separately
    // after discounts, GST, and authoritative distance fees are fully calculated.
    const totalAmount = roundMoney(Number(pricing.totalAmount || 0) + riderTip);
    if (expectedTotalAmount !== undefined && (!Number.isFinite(Number(expectedTotalAmount)) || Math.abs(Number(expectedTotalAmount) - totalAmount) > 0.01)) {
      return res.status(409).json({ code: 'BILLING_CHANGED', error: 'दुकान की कीमतें अपडेट हुई हैं; वर्तमान बिल देखकर ऑर्डर फिर से सबमिट करें।' });
    }

    if (pricing.appliedCoupon) {
      const claimedCoupon = await Coupon.findOneAndUpdate(
        {
          _id: pricing.appliedCoupon._id,
          shopId: shop._id,
          isActive: true,
          $or: [{ usageLimit: 0 }, { $expr: { $lt: ['$usedCount', '$usageLimit'] } }],
        },
        { $inc: { usedCount: 1 } },
        { returnDocument: 'after' }
      ).lean();
      if (!claimedCoupon) {
        return res.status(400).json({
          code: 'COUPON_LIMIT_REACHED',
          error: 'यह कूपन अभी समाप्त हो गया है। कृपया इसे हटाकर ऑर्डर पूरा करें।',
        });
      }
      claimedCouponId = pricing.appliedCoupon._id;
      invalidatePublicReadCache(shop._id);
    }

    const stockCommit = await commitStockDecrements(stockDecrements, true);
    if (stockCommit.error) {
      if (claimedCouponId) {
        await Coupon.updateOne(
          { _id: claimedCouponId, usedCount: { $gt: 0 } },
          { $inc: { usedCount: -1 } }
        );
        invalidatePublicReadCache(shop._id);
        claimedCouponId = null;
      }
      return res.status(400).json({ code: stockCommit.errorCode, error: stockCommit.error });
    }
    committedStockDecrements = stockCommit.applied || [];

    const cleanGps = gpsCheck.clean;

    const randomSuffix = crypto.randomInt(100000, 999999);
    const orderNumber = `GR-${Date.now().toString().slice(-4)}${randomSuffix}`;
    const accessToken = crypto.randomBytes(16).toString('hex');
    const createdNow = new Date();
    const cancelDeadlineAt = new Date(createdNow.getTime() + 5 * 60 * 1000);

    const priorDeliveredCount = await Order.countDocuments({
      phone: cleanPhone,
      status: 'Delivered',
    });

    const villageObj = shop.villageId || null;
    const orderPayload = {
      orderNumber,
      shopId: shop._id,
      shopType: normalizeShopType(shop.shopType),
      villageId: villageObj ? villageObj._id || villageObj : null,
      shopNameHi: shop.nameHi || '',
      shopNameEn: shop.nameEn || '',
      villageNameHi: (villageObj && villageObj.nameHi) || '',
      villageNameEn: (villageObj && villageObj.nameEn) || '',
      deliveryAreaSnapshot: {
        villageId: geoVillage && geoVillage._id ? geoVillage._id : (geoVillage && mongoose.Types.ObjectId.isValid(String(geoVillage)) ? geoVillage : null),
        nameHi: geoVillage && geoVillage.nameHi ? String(geoVillage.nameHi) : '',
        nameEn: geoVillage && geoVillage.nameEn ? String(geoVillage.nameEn) : '',
        serviceRadiusKm: geoVillage ? (geoVillage.serviceRadiusKm == null ? 4 : Number(geoVillage.serviceRadiusKm)) : null,
        distanceMeters: Number.isFinite(deliveryAreaDistanceMeters) ? Math.round(deliveryAreaDistanceMeters) : null,
        distanceType: 'STRAIGHT_LINE',
      },
      platformFee: orderPlatformFee,
      platformFeeDeducted: false,
      accessToken,
      customerName: cleanName,
      phone: cleanPhone,
      address: cleanAddress,
      customerNote: cleanNote,
      gpsLocation: cleanGps,
      isFirstTimeCustomer: priorDeliveredCount === 0,
      items: orderItems,
      subtotal,
      discountAmount: pricing.discountAmount,
      couponCode: pricing.couponCode,
      freeDeliveryWaived: pricing.freeDeliveryWaived === true,
      packagingCharge: pricing.packagingCharge || 0,
      handlingFee: pricing.handlingFee || 0,
      smallCartFee: pricing.smallCartFee || 0,
      customerPlatformFee: pricing.customerPlatformFee || 0,
      customerPlatformFeeMrp: pricing.customerPlatformFeeMrp || 0,
      deliveryCharge: pricing.deliveryCharge,
      baseDeliveryCharge: pricing.baseDeliveryCharge || 0,
      distanceKm: distanceQuote.active ? distanceQuote.distanceKm : null,
      fuelSurcharge: distanceQuote.active ? distanceQuote.fuelSurcharge : 0,
      surgeAmount: distanceQuote.active ? distanceQuote.surgeAmount : 0,
      riderPayout: distanceQuote.active ? distanceQuote.riderPayout : null,
      riderTip,
      totalAmount,
      billingBandId: pricing.billingBandId || '',
      feeBreakdown: pricing.feeBreakdown || [],
      totalMakingCost,
      paymentMethod: 'COD',
      source: 'Website',
      status: 'Pending',
      cancelDeadlineAt,
    };
    if (cleanClientOrderId) orderPayload.clientOrderId = cleanClientOrderId;

    const plainDeliveryCode = generateDeliveryCode();
    orderPayload.deliveryCodeEnc = encryptCustomerPinForAdmin(plainDeliveryCode);
    orderPayload.deliveryCodeRequired = !!orderPayload.deliveryCodeEnc;

    const newOrder = await Order.create(orderPayload);
    let savedAddressSaved = false;
    let savedAddressLimitReached = false;
    const cleanSavedLabel = typeof saveAddressLabel === 'string' ? saveAddressLabel.trim().slice(0, 32) : '';
    if (cleanSavedLabel && customerOwnsCheckoutPhone && cleanGps && Number.isFinite(Number(cleanGps.lat)) && Number.isFinite(Number(cleanGps.lng))) {
      const savedOwner = await CustomerAccount.findOne({ phone: customerSession.phone }).select('savedAddresses').lean();
      const oldAddresses = Array.isArray(savedOwner?.savedAddresses) ? savedOwner.savedAddresses : [];
      const duplicateIndex = oldAddresses.findIndex((a) => Math.abs(Number(a.lat) - Number(cleanGps.lat)) < 0.00012 && Math.abs(Number(a.lng) - Number(cleanGps.lng)) < 0.00012);
      if (duplicateIndex >= 0) {
        oldAddresses[duplicateIndex] = { ...oldAddresses[duplicateIndex], label: cleanSavedLabel, address: cleanAddress, lat: cleanGps.lat, lng: cleanGps.lng, accuracy: cleanGps.accuracy || 0, updatedAt: new Date() };
        try {
          const updateResult = await CustomerAccount.updateOne({ phone: customerSession.phone }, { $set: { savedAddresses: oldAddresses } });
          savedAddressSaved = Boolean(updateResult.matchedCount);
        } catch {}
      } else if (oldAddresses.length < MAX_SAVED_ADDRESSES) {
        try {
          const updateResult = await CustomerAccount.updateOne({ phone: customerSession.phone }, { $push: { savedAddresses: { label: cleanSavedLabel, address: cleanAddress, lat: cleanGps.lat, lng: cleanGps.lng, accuracy: cleanGps.accuracy || 0, updatedAt: new Date() } } });
          savedAddressSaved = Boolean(updateResult.modifiedCount || updateResult.matchedCount);
        } catch {}
      } else {
        savedAddressLimitReached = true;
      }
    }
    claimedCouponId = null;
    committedStockDecrements = [];

    // Fire-and-forget High-Urgency Lock-Screen Web Push to Shopkeeper (VENDOR) & SUPER_ADMIN
    const itemBrief = orderItems
      .slice(0, 3)
      .map((it) => `${it.nameHi} ×${it.quantity}`)
      .join(', ');
    const brandCfg = await getBrandConfig();
    const vendorVoiceHi = `ध्यान दीजिए! ${brandCfg.brandNameHi} पर ${newOrder.totalAmount} रुपये का नया ऑर्डर आया है। जल्दी से स्वीकार करें!`;
    dispatchWebPushFilter(
      {
        role: 'VENDOR',
        shopId: shop._id,
        vendorSessionId: shop.activeVendorSessionId || '',
      },
      {
        type: 'NEW_ORDER',
        orderNumber: newOrder.orderNumber,
        amount: newOrder.totalAmount,
        voiceTextHi: vendorVoiceHi,
        title: `🚨 ₹${newOrder.totalAmount} का नया ऑर्डर आया है! (${newOrder.orderNumber})`,
        body: `${shop.nameHi || 'दुकान'}: ${itemBrief}${orderItems.length > 3 ? '...' : ''} • जल्दी से स्वीकार करें!`,
        url: '/?openAdmin=orders',
        tag: `new-order-${newOrder.orderNumber}`,
        requireInteraction: true,
        vibrate: [600, 150, 600, 150, 800, 180, 1000],
      },
      { urgency: 'high', ttl: 3600 }
    ).catch(() => {});

    res.status(201).json({
      message: 'Order placed successfully!',
      savedAddressSaved,
      savedAddressLimitReached,
      customerPinSession: customerPinSessionToken,
      serverNow: createdNow.toISOString(),
      order: {
        orderNumber: newOrder.orderNumber,
        accessToken: newOrder.accessToken,
        deliveryCode: newOrder.deliveryCodeRequired ? plainDeliveryCode : '',
        shopId: String(shop._id),
        shopType: normalizeShopType(shop.shopType),
        shopNameHi: newOrder.shopNameHi,
        shopNameEn: newOrder.shopNameEn,
        villageNameHi: newOrder.villageNameHi,
        villageNameEn: newOrder.villageNameEn,
        customerName: newOrder.customerName,
        phone: newOrder.phone,
        address: newOrder.address,
        gpsLocation: newOrder.gpsLocation,
        status: newOrder.status,
        subtotal: newOrder.subtotal,
        discountAmount: newOrder.discountAmount,
        couponCode: newOrder.couponCode,
        packagingCharge: newOrder.packagingCharge || 0,
        handlingFee: newOrder.handlingFee || 0,
        smallCartFee: newOrder.smallCartFee || 0,
        customerPlatformFee: newOrder.customerPlatformFee || 0,
        customerPlatformFeeMrp: newOrder.customerPlatformFeeMrp || 0,
        deliveryCharge: newOrder.deliveryCharge,
        baseDeliveryCharge: newOrder.baseDeliveryCharge || 0,
        distanceKm: newOrder.distanceKm ?? null, fuelSurcharge: newOrder.fuelSurcharge || 0, surgeAmount: newOrder.surgeAmount || 0, riderPayout: newOrder.riderPayout ?? null,
        riderTip: newOrder.riderTip || 0,
        totalAmount: newOrder.totalAmount,
        billingBandId: newOrder.billingBandId || '',
        feeBreakdown: newOrder.feeBreakdown || [],
        paymentMethod: newOrder.paymentMethod,
        items: newOrder.items.map((it) => ({
          menuItemId: it.menuItemId,
          variantId: it.variantId || '',
          variantLabelHi: it.variantLabelHi || '',
          variantLabelEn: it.variantLabelEn || '',
          unitText: it.unitText || '',
          nameHi: it.nameHi,
          nameEn: it.nameEn,
          quantity: it.quantity,
          sellingPrice: it.sellingPrice,
          mrpPrice: it.mrpPrice || it.sellingPrice,
          mrpMode: it.mrpMode || null,
        })),
        cancelDeadlineAt: newOrder.cancelDeadlineAt,
        createdAt: newOrder.createdAt,
      },
    });
  } catch (err) {
    if (claimedCouponId) {
      await Coupon.updateOne(
        { _id: claimedCouponId, usedCount: { $gt: 0 } },
        { $inc: { usedCount: -1 } }
      ).catch(() => {});
    }
    for (const dec of committedStockDecrements) {
      await restoreSingleStockEntry(dec).catch(() => {});
    }
    if (claimedCouponId || committedStockDecrements.length > 0) {
      invalidatePublicReadCache();
    }
    if (err && err.code === 11000 && err.keyPattern && err.keyPattern.clientOrderId) {
      return res.status(409).json({
        code: 'ORDER_ALREADY_PLACED',
        error: 'Yeh order pehle hi place ho chuka hai. Order history check karein.',
      });
    }
    console.error('POST /api/orders error:', err);
    res.status(500).json({ error: 'Could not place order. Please try again.' });
  }
});

function attachDeliveryCodeForCustomer(ord) {
  // These endpoints have already verified order ownership. Keep the PIN visible for every active status.
  if (ord.deliveryCodeEnc && ord.deliveryCodeRequired && !['Delivered', 'Cancelled'].includes(ord.status)) {
    ord.deliveryCode = decryptCustomerPinForAdmin(ord.deliveryCodeEnc);
  } else {
    ord.deliveryCode = '';
  }
  delete ord.deliveryCodeEnc;
}

const ORDER_STATUS_RANK = {
  Pending: 0,
  Accepted: 0.5,
  Cooking: 1,
  Packing: 1,
  'Ready for Pickup': 1.5,
  'Out for Delivery': 2,
  Delivered: 3,
  Cancelled: 99,
};

async function applyScheduledOrderTransition(orderDoc, now = new Date()) {
  if (!orderDoc || orderDoc.status === 'Delivered' || orderDoc.status === 'Cancelled') {
    return orderDoc;
  }
  const sch = orderDoc.statusSchedule;
  if (!sch) return orderDoc;

  const curRank = ORDER_STATUS_RANK[orderDoc.status] ?? 0;
  let nextStatus = orderDoc.status;

  // Scheduled timestamps may automate prep only. Dispatch/pickup and delivery must be explicit rider events.
  if (sch.outForDeliveryAt && now >= new Date(sch.outForDeliveryAt) && orderDoc.status === 'Ready for Pickup' && orderDoc.readyForPickupAt && orderDoc.assignedRider?.riderId) {
    nextStatus = orderDoc.status;
  } else if (sch.cookingAt && now >= new Date(sch.cookingAt) && orderDoc.status === 'Accepted') {
    nextStatus = normalizeShopType(orderDoc.shopType) === 'FOOD_BAKERY' ? 'Cooking' : 'Packing';
  }

  if (nextStatus !== orderDoc.status) {
    const updateSet = { status: nextStatus };
    if (nextStatus === 'Delivered') {
      if (!orderDoc.paymentCollectedMode || orderDoc.paymentCollectedMode === 'Pending') {
        updateSet.paymentCollectedMode = 'Cash';
      }
      updateSet.statusSchedule = {
        cookingAt: null,
        outForDeliveryAt: null,
        deliveredAt: null,
        etaEndsAt: null,
        noteHi: '',
        noteEn: '',
        updatedAt: null,
      };
    }
    const updFilter = { _id: orderDoc._id, status: orderDoc.status };
    if (nextStatus === 'Delivered') updFilter.deliveryCodeRequired = { $ne: true };
    if (nextStatus === 'Delivered') updateSet.deliveredVia = 'Shop';
    const updRes = await Order.updateOne(updFilter, { $set: updateSet });
    if (updRes.modifiedCount === 1) {
      orderDoc.status = nextStatus;
      if (updateSet.paymentCollectedMode) orderDoc.paymentCollectedMode = updateSet.paymentCollectedMode;
      if (updateSet.statusSchedule) orderDoc.statusSchedule = updateSet.statusSchedule;
      if (['Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery', 'Delivered'].includes(nextStatus)) {
        await settleOrderPlatformFee(orderDoc._id, nextStatus).catch((e) =>
          console.error('Scheduled settleOrderPlatformFee error:', e)
        );
      }
      if (nextStatus === 'Delivered' && orderDoc.shopId) {
        await Shop.updateOne({ _id: orderDoc.shopId }, { $inc: { totalOrdersDelivered: 1 } }).catch(() => {});
      }
    }
  }
  return orderDoc;
}

app.get('/api/orders/history', orderLookupLimiter, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone(req.query.phone || '');
    if (!cleanPhone) {
      return res.status(400).json({ code: 'INVALID_PHONE', error: 'Valid 10-digit phone number is required.' });
    }
    const tokenSet = extractOrderTokenSet(req);
    const pinSessionPhone = await getVerifiedPinSessionPhone(req);
    const customerSession = await getVerifiedCustomerSession(req);
    const sessionVerified = pinSessionPhone === cleanPhone || Boolean(customerSession?.allowedPhones?.includes(cleanPhone));
    const authAccount = await CustomerAccount.findOne({ $or: [{ phone: cleanPhone }, { secondaryPhone: cleanPhone }] }).select('phone secondaryPhone pinHash lockedUntil').lean().catch(() => null);
    const requirePinSession = !!(authAccount && authAccount.pinHash) && !sessionVerified;
    const historyPhones = sessionVerified && customerSession?.allowedPhones?.includes(cleanPhone) ? customerSession.allowedPhones : [cleanPhone];
    const orders = await Order.find({
      phone: { $in: historyPhones },
      hiddenByCustomer: { $ne: true },
    })
      .select(
        'orderNumber shopId shopNameHi shopNameEn villageNameHi villageNameEn accessToken customerName phone address status subtotal discountAmount couponCode freeDeliveryWaived packagingCharge handlingFee smallCartFee customerPlatformFee customerPlatformFeeMrp deliveryCharge baseDeliveryCharge distanceKm fuelSurcharge surgeAmount riderPayout riderTip totalAmount billingBandId feeBreakdown assignedRider statusSchedule cancelDeadlineAt cancelledBy cancelledAt unreachableDispute items createdAt updatedAt paymentCollectedMode deliveryCodeRequired +deliveryCodeEnc'
      )
      .sort({ createdAt: -1 })
      .limit(50)
      .lean();

    const now = new Date();
    const safeOrders = [];
    let anyTokenVerified = false;
    for (const ord of orders) {
      if (['Pending', 'Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery'].includes(ord.status)) {
        await applyScheduledOrderTransition(ord, now);
      }
      if (!ord.cancelDeadlineAt && ord.createdAt) {
        ord.cancelDeadlineAt = new Date(new Date(ord.createdAt).getTime() + 5 * 60 * 1000);
      }
      const tokenVerified = !requirePinSession && hasValidOrderToken(ord, tokenSet);
      if (tokenVerified) anyTokenVerified = true;
      const verifiedOwner = sessionVerified || tokenVerified;
      // STRICT PRIVACY: unverified orders are never returned (no name/address/items leak)
      if (!verifiedOwner) continue;
      const safeOrd = { ...ord };
      delete safeOrd.accessToken;
      attachDeliveryCodeForCustomer(safeOrd);
      safeOrd.canModifyFromDevice = true;
      safeOrders.push(safeOrd);
    }

    const hasPin = !!(authAccount && authAccount.pinHash);
    const pinLocked = !!(authAccount && authAccount.lockedUntil && new Date(authAccount.lockedUntil) > now);

    if (!sessionVerified && !anyTokenVerified) {
      return res.json({ orders: [], needsPin: true, hasPin, pinLocked, serverNow: now.toISOString() });
    }

    res.json({ orders: safeOrders, needsPin: false, hasPin, pinLocked, serverNow: now.toISOString() });
  } catch (err) {
    console.error('GET /api/orders/history error:', err);
    res.status(500).json({ error: 'Failed to load order history.' });
  }
});

async function handleHideCustomerOrder(req, res) {
  try {
    const cleanPhone = normalizeIndianPhone((req.body && req.body.phone) || req.query.phone || '');
    if (!cleanPhone) {
      return res.status(400).json({ code: 'INVALID_PHONE', error: 'Valid 10-digit phone number is required.' });
    }
    const cleanOrderNum = String(req.params.orderNumber || '').trim().toUpperCase();
    const order = await Order.findOne({ orderNumber: cleanOrderNum, phone: cleanPhone }).lean();
    if (!order) {
      return res.status(404).json({ code: 'ORDER_NOT_FOUND', error: 'Order not found.' });
    }

    const tokenSet = extractOrderTokenSet(req);
    const pinSessionPhone = await getVerifiedPinSessionPhone(req);
    const customerSession = await getVerifiedCustomerSession(req);
    const authAccount = await CustomerAccount.findOne({ $or: [{ phone: cleanPhone }, { secondaryPhone: cleanPhone }] }).select('phone secondaryPhone pinHash').lean();
    if (pinSessionPhone !== cleanPhone && !customerSession?.allowedPhones?.includes(cleanPhone) && ((authAccount && authAccount.pinHash) || !hasValidOrderToken(order, tokenSet))) {
      return res.status(403).json({
        code: 'ORDER_TOKEN_REQUIRED',
        error: 'For your privacy, orders can only be modified from the device used to place them or after PIN verification.',
      });
    }

    const now = new Date();
    await applyScheduledOrderTransition(order, now);

    if (!['Delivered', 'Cancelled'].includes(order.status)) {
      return res.status(400).json({
        code: 'CANNOT_DELETE_ACTIVE_ORDER',
        error: 'Only delivered or cancelled orders can be deleted from your history.',
        serverNow: now.toISOString(),
      });
    }

    await Order.updateOne(
      { _id: order._id },
      { $set: { hiddenByCustomer: true, customerHiddenAt: now } }
    );

    res.json({
      message: 'Order deleted from your history.',
      orderNumber: cleanOrderNum,
      serverNow: now.toISOString(),
    });
  } catch (err) {
    console.error('Hide customer order error:', err);
    res.status(500).json({ error: 'Failed to delete order from history.' });
  }
}

app.delete('/api/orders/:orderNumber/history', orderHistoryActionLimiter, handleHideCustomerOrder);
app.post('/api/orders/:orderNumber/hide', orderHistoryActionLimiter, handleHideCustomerOrder);

app.get('/api/orders/track/:orderNumber', orderLookupLimiter, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone(req.query.phone || '');
    if (!cleanPhone) {
      return res.status(400).json({ error: 'Valid 10-digit phone number is required.' });
    }
    const cleanOrderNum = String(req.params.orderNumber || '').trim().toUpperCase();
    const order = await Order.findOne({
      orderNumber: cleanOrderNum,
      phone: cleanPhone,
    })
      .select(
        'orderNumber shopId shopNameHi shopNameEn villageNameHi villageNameEn accessToken customerName phone address status subtotal packagingCharge handlingFee smallCartFee customerPlatformFee customerPlatformFeeMrp deliveryCharge baseDeliveryCharge distanceKm fuelSurcharge surgeAmount riderPayout riderTip totalAmount billingBandId feeBreakdown discountAmount couponCode assignedRider statusSchedule cancelDeadlineAt cancelledBy cancelledAt unreachableDispute items createdAt updatedAt paymentCollectedMode deliveryCodeRequired +deliveryCodeEnc'
      )
      .lean();

    if (!order) {
      return res.status(404).json({ error: 'Order not found.' });
    }

    const tokenSet = extractOrderTokenSet(req);
    const pinSessionPhone = await getVerifiedPinSessionPhone(req);
    const customerSession = await getVerifiedCustomerSession(req);
    const authAccount = await CustomerAccount.findOne({ $or: [{ phone: cleanPhone }, { secondaryPhone: cleanPhone }] }).select('phone secondaryPhone pinHash').lean();
    const verifiedOwner = pinSessionPhone === cleanPhone || Boolean(customerSession?.allowedPhones?.includes(cleanPhone)) || (!(authAccount && authAccount.pinHash) && hasValidOrderToken(order, tokenSet));
    if (!verifiedOwner) {
      return res.status(403).json({
        code: 'PIN_REQUIRED',
        error: 'For your privacy, please verify with your 4-digit PIN to track this order.',
        hasPin: !!(authAccount && authAccount.pinHash),
        serverNow: new Date().toISOString(),
      });
    }

    const now = new Date();
    await applyScheduledOrderTransition(order, now);
    if (!order.cancelDeadlineAt && order.createdAt) {
      order.cancelDeadlineAt = new Date(new Date(order.createdAt).getTime() + 5 * 60 * 1000);
    }
    const safeOrder = { ...order };
    delete safeOrder.accessToken;
    attachDeliveryCodeForCustomer(safeOrder);
    safeOrder.canModifyFromDevice = true;

    res.json({ order: safeOrder, serverNow: now.toISOString() });
  } catch (err) {
    console.error('GET /api/orders/track error:', err);
    res.status(500).json({ error: 'Failed to check order status.' });
  }
});

app.post('/api/orders/:orderNumber/cancel', orderCancelLimiter, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone((req.body && req.body.phone) || req.query.phone || '');
    if (!cleanPhone) {
      return res.status(400).json({ code: 'INVALID_PHONE', error: 'Valid 10-digit phone number is required.' });
    }
    const cleanOrderNum = String(req.params.orderNumber || '').trim().toUpperCase();
    const order = await Order.findOne({ orderNumber: cleanOrderNum, phone: cleanPhone }).lean();
    if (!order) {
      return res.status(404).json({ code: 'ORDER_NOT_FOUND', error: 'Order not found.' });
    }

    const tokenSet = extractOrderTokenSet(req);
    const pinSessionPhone = await getVerifiedPinSessionPhone(req);
    const customerSession = await getVerifiedCustomerSession(req);
    const authAccount = await CustomerAccount.findOne({ $or: [{ phone: cleanPhone }, { secondaryPhone: cleanPhone }] }).select('phone secondaryPhone pinHash').lean();
    if (pinSessionPhone !== cleanPhone && !customerSession?.allowedPhones?.includes(cleanPhone) && ((authAccount && authAccount.pinHash) || !hasValidOrderToken(order, tokenSet))) {
      return res.status(403).json({
        code: 'ORDER_TOKEN_REQUIRED',
        error: 'For your safety, this order can only be cancelled from the device used to place it or after PIN verification.',
      });
    }

    const now = new Date();
    await applyScheduledOrderTransition(order, now);

    if (order.status === 'Cancelled') {
      const safeCancelled = { ...order };
      delete safeCancelled.accessToken;
      return res.json({
        message: 'Order is already cancelled.',
        order: safeCancelled,
        serverNow: now.toISOString(),
      });
    }
    if (order.status === 'Delivered' || order.status === 'Out for Delivery') {
      return res.status(403).json({
        code: 'CANCEL_NOT_ALLOWED_STATUS',
        error: 'Order is already out for delivery or delivered and cannot be cancelled.',
        serverNow: now.toISOString(),
      });
    }

    const deadline = order.cancelDeadlineAt
      ? new Date(order.cancelDeadlineAt)
      : new Date(new Date(order.createdAt).getTime() + 5 * 60 * 1000);

    if (now.getTime() > deadline.getTime()) {
      return res.status(403).json({
        code: 'CANCEL_WINDOW_EXPIRED',
        error: '5-minute cancellation window has expired. Your order is locked and must be accepted.',
        serverNow: now.toISOString(),
        cancelDeadlineAt: deadline.toISOString(),
      });
    }

    const updated = await Order.findOneAndUpdate(
      {
        _id: order._id,
        status: { $in: ['Pending', 'Accepted', 'Cooking', 'Packing', 'Ready for Pickup'] },
        stockRestored: { $ne: true },
        $or: [{ cancelDeadlineAt: { $gte: now } }, { cancelDeadlineAt: null }],
      },
      {
        $set: {
          status: 'Cancelled',
          cancelledBy: 'Customer',
          cancelledAt: now,
          stockRestored: true,
          paymentCollectedMode: 'Pending',
          adminNote: order.adminNote
            ? `${order.adminNote} | Customer cancelled within 5m`
            : 'Customer cancelled within 5m window',
          statusSchedule: {
            cookingAt: null,
            outForDeliveryAt: null,
            deliveredAt: null,
            etaEndsAt: null,
            noteHi: '',
            noteEn: '',
            updatedAt: null,
          },
        },
      },
      { returnDocument: 'after' }
    ).lean();

    if (!updated) {
      return res.status(409).json({
        code: 'CANCEL_CONFLICT',
        error: 'Order could not be cancelled (already locked or updated).',
        serverNow: now.toISOString(),
      });
    }

    // Safely restore limited-stock items without overriding manual Out-of-Stock toggles
    try {
      await restoreMenuStockSafely(order.items);
    } catch (restoreErr) {
      console.error('Cancel: stock restore failed (order already cancelled):', restoreErr);
    }

    // Restore coupon usage count if a coupon was applied
    if (order.couponCode) {
      try {
        const cpFilter = order.shopId
          ? { shopId: order.shopId, code: order.couponCode, usedCount: { $gt: 0 } }
          : { code: order.couponCode, usedCount: { $gt: 0 } };
        await Coupon.updateOne(cpFilter, { $inc: { usedCount: -1 } });
        invalidatePublicReadCache(order.shopId || null);
      } catch (couponErr) {
        console.error('Cancel: coupon restore failed (order already cancelled):', couponErr);
      }
    }

    // Refund platform fee back to shopkeeper if customer legitimately cancelled within 5-min window after shopkeeper accepted
    if (updated.platformFeeDeducted) {
      await settleOrderPlatformFee(updated._id, 'Cancelled', {
        allowRefund: true,
        refundReason: 'Customer cancelled within 5-min window',
      }).catch(() => {});
    }

    res.json({
      message: 'Order cancelled successfully within the 5-minute window.',
      serverNow: now.toISOString(),
      order: {
        orderNumber: updated.orderNumber,
        customerName: updated.customerName,
        address: updated.address,
        status: updated.status,
        cancelledBy: updated.cancelledBy,
        cancelledAt: updated.cancelledAt,
        cancelDeadlineAt: deadline,
      },
    });
  } catch (err) {
    console.error('POST /api/orders/:orderNumber/cancel error:', err);
    res.status(500).json({ error: 'Could not cancel order. Please try again.' });
  }
});

app.post('/api/orders/:orderNumber/report-issue', orderHistoryActionLimiter, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone((req.body && req.body.phone) || req.query.phone || '');
    if (!cleanPhone) {
      return res.status(400).json({ code: 'INVALID_PHONE', error: 'Valid 10-digit phone number is required.' });
    }
    const cleanOrderNum = String(req.params.orderNumber || '').trim().toUpperCase();
    const order = await Order.findOne({ orderNumber: cleanOrderNum, phone: cleanPhone }).lean();
    if (!order) {
      return res.status(404).json({ code: 'ORDER_NOT_FOUND', error: 'Order not found.' });
    }
    const tokenSet = extractOrderTokenSet(req);
    const pinSessionPhone = await getVerifiedPinSessionPhone(req);
    const customerSession = await getVerifiedCustomerSession(req);
    const authAccount = await CustomerAccount.findOne({ $or: [{ phone: cleanPhone }, { secondaryPhone: cleanPhone }] }).select('phone secondaryPhone pinHash').lean();
    if (pinSessionPhone !== cleanPhone && !customerSession?.allowedPhones?.includes(cleanPhone) && ((authAccount && authAccount.pinHash) || !hasValidOrderToken(order, tokenSet))) {
      return res.status(403).json({
        code: 'ORDER_TOKEN_REQUIRED',
        error: 'Please verify your PIN or use the ordering device to report an issue.',
      });
    }
    const cleanReason = String((req.body && req.body.reason) || 'Order received / wrongly marked cancelled or pending').trim().slice(0, 240);
    await Order.updateOne(
      { _id: order._id },
      {
        $set: {
          customerIssueReport: {
            reported: true,
            reason: cleanReason,
            reportedAt: new Date(),
          },
        },
      }
    );
    res.json({ reported: true, orderNumber: cleanOrderNum });
  } catch (err) {
    console.error('POST /api/orders/:orderNumber/report-issue error:', err);
    res.status(500).json({ error: 'Could not submit issue report.' });
  }
});

// ----------------------------------------------------------------------------
// 4B. GOOGLE CUSTOMER IDENTITY, DEVICE BINDING, PASSWORD & SAVED ADDRESSES
// ----------------------------------------------------------------------------
app.post('/api/customers/google-nonce', pinVerifyLimiter, async (req, res) => {
  try {
    const deviceKey = normalizeCustomerDeviceKey(req.body?.deviceKey);
    if (!deviceKey) return res.status(400).json({ code: 'DEVICE_KEY_REQUIRED', error: 'डिवाइस की सुरक्षा पहचान उपलब्ध नहीं है।' });
    const nonce = crypto.randomBytes(32).toString('base64url');
    const nonceHash = crypto.createHash('sha256').update(nonce).digest('hex');
    const now = new Date();
    await CustomerGoogleNonce.create({ nonceHash, deviceKey, expiresAt: new Date(now.getTime() + 5 * 60 * 1000), stage: 'issued' });
    res.json({ nonce, expiresInSeconds: 300 });
  } catch (err) {
    console.error('POST /api/customers/google-nonce error:', err);
    res.status(500).json({ error: 'Google साइन-इन सुरक्षा जाँच शुरू नहीं हो सकी।' });
  }
});

async function acceptGoogleNonceStep(nonce, deviceKey, credential, profile, allowVerifiedRepeat = false) {
  const rawNonce = String(nonce || '');
  if (rawNonce.length < 32 || rawNonce.length > 100 || !deviceKey || !profile?.sub) return false;
  const nonceHash = crypto.createHash('sha256').update(rawNonce).digest('hex');
  const credentialHash = crypto.createHash('sha256').update(String(credential)).digest('hex');
  const filter = { nonceHash, deviceKey, expiresAt: { $gt: new Date() } };
  if (allowVerifiedRepeat) {
    filter.$or = [
      { stage: 'issued' },
      { stage: 'verified', credentialHash, sub: profile.sub },
    ];
  } else filter.stage = 'issued';
  const accepted = await CustomerGoogleNonce.findOneAndUpdate(
    filter,
    { $set: { stage: 'verified', credentialHash, sub: String(profile.sub) } },
    { returnDocument: 'after' }
  ).select('_id').lean();
  return Boolean(accepted);
}

app.post('/api/customers/google-auth', pinVerifyLimiter, async (req, res) => {
  try {
    const profile = await verifyGoogleIdToken(req.body?.credential, req.body?.nonce || '');
    if (!profile) return res.status(401).json({ code: 'GOOGLE_TOKEN_INVALID', error: 'Google sign-in verify नहीं हो सका। फिर से कोशिश करें।' });
    const deviceKey = normalizeCustomerDeviceKey(req.body?.deviceKey);
    if (!deviceKey) return res.status(400).json({ code: 'DEVICE_KEY_REQUIRED', error: 'इस डिवाइस की सुरक्षा पहचान उपलब्ध नहीं है।' });
    if (!(await acceptGoogleNonceStep(req.body?.nonce, deviceKey, req.body?.credential, profile, false))) return res.status(401).json({ code: 'GOOGLE_NONCE_INVALID', error: 'साइन-इन सुरक्षा समय समाप्त हुआ; फिर से कोशिश करें।' });
    const account = await CustomerAccount.findOne({ googleSub: profile.sub }).lean();
    if (!account) return res.json({ needsProfile: true, googleProfile: { name: profile.name, email: profile.email }, serverNow: new Date().toISOString() });
    const bind = await bindCustomerPhoneToDevice(deviceKey, account.phone, profile.sub);
    if (!bind.ok) return res.status(403).json({ code: bind.code, error: bind.message || 'इस डिवाइस की मोबाइल नंबर सीमा पूरी हो चुकी है।' });
    if (!account.primaryDeviceKey) await CustomerAccount.updateOne({ _id: account._id, primaryDeviceKey: '' }, { $set: { primaryDeviceKey: deviceKey } });
    const fresh = await CustomerAccount.findById(account._id).lean();
    const nonceHash = crypto.createHash('sha256').update(String(req.body?.nonce || '')).digest('hex');
    await CustomerGoogleNonce.deleteOne({ nonceHash });
    return res.json({ needsProfile: false, customerSession: createCustomerSessionToken(fresh, deviceKey), profile: { phone: fresh.phone, secondaryPhone: fresh.secondaryPhone || '', googleName: fresh.googleName || profile.name || '', customerName: fresh.customerName, email: fresh.googleEmail || profile.email, mobileChangeUsed: !!fresh.mobileChangeUsed, mobileChangeRequest: fresh.mobileChangeRequest || {}, savedAddresses: fresh.savedAddresses || [] }, serverNow: new Date().toISOString() });
  } catch (err) {
    console.error('POST /api/customers/google-auth error:', err);
    res.status(500).json({ error: 'Google sign-in फिलहाल पूरा नहीं हो सका।' });
  }
});

app.post('/api/customers/register', pinVerifyLimiter, async (req, res) => {
  try {
    const profile = await verifyGoogleIdToken(req.body?.credential, req.body?.nonce || '');
    const phone = normalizeIndianPhone(req.body?.phone || '');
    const deviceKey = normalizeCustomerDeviceKey(req.body?.deviceKey);
    const password = typeof req.body?.password === 'string' ? req.body.password : '';
    const customerName = typeof req.body?.customerName === 'string' ? req.body.customerName.trim().slice(0, 100) : '';
    if (!profile) return res.status(401).json({ code: 'GOOGLE_TOKEN_INVALID', error: 'Google sign-in verify नहीं हो सका।' });
    if (!phone) return res.status(400).json({ code: 'INVALID_PHONE', error: '10 अंकों का सही मोबाइल नंबर चुनें।' });
    if (!deviceKey) return res.status(400).json({ code: 'DEVICE_KEY_REQUIRED', error: 'डिवाइस सुरक्षा पहचान उपलब्ध नहीं है।' });
    if (!(await acceptGoogleNonceStep(req.body?.nonce, deviceKey, req.body?.credential, profile, true))) return res.status(401).json({ code: 'GOOGLE_NONCE_INVALID', error: 'Google साइन-इन दोबारा शुरू करें।' });
    if (password.length < 8 || password.length > 72) return res.status(400).json({ code: 'PASSWORD_POLICY', error: 'पासवर्ड कम से कम 8 अक्षरों का होना चाहिए।' });
    if (customerName.length < 2) return res.status(400).json({ code: 'INVALID_NAME', error: 'कृपया पूरा नाम लिखें।' });
    const existing = await CustomerAccount.findOne({ phone }).lean();
    if (!existing && await CustomerAccount.exists({ secondaryPhone: phone })) return res.status(409).json({ code: 'PHONE_ALREADY_REGISTERED', error: 'यह मोबाइल नंबर किसी मौजूदा HaatLo खाते से जुड़ा है। लॉगिन करें।' });
    if (existing && existing.googleSub && existing.googleSub !== profile.sub) return res.status(409).json({ code: 'PHONE_LINKED_TO_OTHER_GOOGLE', error: 'यह नंबर किसी दूसरे Google खाते से जुड़ा है। सहायता के लिए ग्राहक सहायता से संपर्क करें।' });
    if (existing && !existing.googleSub) {
      const deviceProof = existing.primaryDeviceKey && existing.primaryDeviceKey === deviceKey;
      const legacySessionProof = (await getVerifiedPinSessionPhone(req)) === phone;
      const priorOrders = await Order.find({ phone }).sort({ createdAt: -1 }).limit(30).select('accessToken').lean();
      const orderProof = priorOrders.some((o) => hasValidOrderToken(o, extractOrderTokenSet(req)));
      if ((existing.pinHash || priorOrders.length) && !deviceProof && !orderProof && !legacySessionProof) {
        return res.status(403).json({ code: 'LEGACY_ACCOUNT_LINK_REQUIRED', error: 'इस मोबाइल नंबर पर पहले से पुराना PIN/ऑर्डर वाला खाता मौजूद है। सुरक्षा के लिए इस डिवाइस से उस खाते का पुराना प्रमाण नहीं मिला। उसी पुराने डिवाइस/ब्राउज़र की ऑर्डर हिस्ट्री से कोशिश करें; अगर इस खाते का पासवर्ड पहले से है तो वापस जाकर मोबाइल + पासवर्ड से लॉगिन करें। पुराना access न हो तो केवल तभी HaatLo Super Admin से पहचान जाँच के बाद पुराना खाता और ऑर्डर हिस्ट्री स्थायी रूप से हटवाएँ, जब आप इसे मिटाने के लिए सहमत हों—यह वापस नहीं होगा। उसके बाद Google से नया खाता बनाएँ।' });
      }
    }
    const bind = await bindCustomerPhoneToDevice(deviceKey, phone, profile.sub);
    if (!bind.ok) return res.status(403).json({ code: bind.code, error: bind.message });
    const set = { googleSub: profile.sub, googleName: existing?.googleSub ? (existing.googleName || '') : String(profile.name || '').trim().slice(0, 100), googleEmail: profile.email, passwordHash: hashCustomerPassword(password), customerName, primaryDeviceKey: existing?.primaryDeviceKey || deviceKey };
    let account;
    if (existing) {
      account = await CustomerAccount.findOneAndUpdate({ _id: existing._id, $or: [{ googleSub: '' }, { googleSub: profile.sub }, { googleSub: { $exists: false } }] }, { $set: set }, { returnDocument: 'after' }).lean();
      if (!account) return res.status(409).json({ code: 'ACCOUNT_LINK_CONFLICT', error: 'यह नंबर पहले से किसी दूसरे खाते से जुड़ा है।' });
    } else {
      try { account = await CustomerAccount.create({ phone, ...set, savedAddresses: [] }); }
      catch (err) { if (err?.code === 11000) return res.status(409).json({ code: 'ACCOUNT_EXISTS', error: 'यह मोबाइल नंबर पहले से रजिस्टर्ड है। लॉगिन करें।' }); throw err; }
      account = account.toObject();
    }
    const nonceHash = crypto.createHash('sha256').update(String(req.body?.nonce || '')).digest('hex');
    await CustomerGoogleNonce.deleteOne({ nonceHash });
    return res.status(201).json({ customerSession: createCustomerSessionToken(account, deviceKey), profile: { phone: account.phone, secondaryPhone: account.secondaryPhone || '', googleName: account.googleName || '', customerName: account.customerName, email: account.googleEmail, mobileChangeUsed: !!account.mobileChangeUsed, mobileChangeRequest: account.mobileChangeRequest || {}, savedAddresses: account.savedAddresses || [] }, serverNow: new Date().toISOString() });
  } catch (err) {
    console.error('POST /api/customers/register error:', err);
    res.status(500).json({ error: 'अकाउंट सेटअप पूरा नहीं हो सका।' });
  }
});

app.post('/api/customers/login', pinVerifyLimiter, async (req, res) => {
  try {
    const phone = normalizeIndianPhone(req.body?.phone || '');
    const password = typeof req.body?.password === 'string' ? req.body.password : '';
    const deviceKey = normalizeCustomerDeviceKey(req.body?.deviceKey);
    if (!phone || !password || !deviceKey) return res.status(400).json({ code: 'LOGIN_FIELDS_REQUIRED', error: 'मोबाइल नंबर, पासवर्ड और डिवाइस जाँच आवश्यक है।' });
    const account = await CustomerAccount.findOne({ $or: [{ phone }, { secondaryPhone: phone }] }).lean();
    if (!account?.passwordHash || !verifyCustomerPassword(password, account.passwordHash)) return res.status(401).json({ code: 'LOGIN_INVALID', error: 'मोबाइल नंबर या पासवर्ड सही नहीं है।' });
    const bind = await bindCustomerPhoneToDevice(deviceKey, account.phone, account.googleSub || '');
    if (!bind.ok) return res.status(403).json({ code: bind.code, error: bind.message });
    if (!account.primaryDeviceKey) await CustomerAccount.updateOne({ _id: account._id, primaryDeviceKey: '' }, { $set: { primaryDeviceKey: deviceKey } });
    const fresh = await CustomerAccount.findById(account._id).lean();
    res.json({ customerSession: createCustomerSessionToken(fresh, deviceKey), profile: { phone: fresh.phone, secondaryPhone: fresh.secondaryPhone || '', googleName: fresh.googleName || '', customerName: fresh.customerName, email: fresh.googleEmail, mobileChangeUsed: !!fresh.mobileChangeUsed, mobileChangeRequest: fresh.mobileChangeRequest || {}, savedAddresses: fresh.savedAddresses || [] }, serverNow: new Date().toISOString() });
  } catch (err) {
    console.error('POST /api/customers/login error:', err);
    res.status(500).json({ error: 'लॉगिन पूरा नहीं हो सका।' });
  }
});

app.get('/api/customers/profile', orderLookupLimiter, async (req, res) => {
  try {
    const session = await getVerifiedCustomerSession(req);
    if (!session) return res.status(401).json({ code: 'CUSTOMER_LOGIN_REQUIRED', error: 'कृपया पहले लॉगिन करें।' });
    const account = await CustomerAccount.findOne({ phone: session.phone }).select('phone secondaryPhone googleName googleEmail customerName savedAddresses mobileChangeUsed mobileChangeRequest').lean();
    const historyPhones = [session.phone, account?.secondaryPhone].filter(Boolean);
    const lastDelivered = await Order.findOne({ phone: { $in: historyPhones }, status: 'Delivered' }).sort({ createdAt: -1 }).select('customerName phone address gpsLocation createdAt').lean();
    res.json({ profile: { ...account, savedAddresses: account?.savedAddresses || [], lastDelivered }, serverNow: new Date().toISOString() });
  } catch (err) { console.error('GET /api/customers/profile error:', err); res.status(500).json({ error: 'ग्राहक प्रोफाइल लोड नहीं हो सकी।' }); }
});

app.post('/api/customers/session/refresh', async (req, res) => {
  try {
    const session = await getVerifiedCustomerSession(req);
    if (!session) return res.status(401).json({ code: 'CUSTOMER_LOGIN_REQUIRED', error: 'कृपया फिर से लॉगिन करें।' });
    const account = session.account;
    res.json({
      customerSession: createCustomerSessionToken(account, session.deviceKey, session.payload),
      profile: { phone: account.phone, secondaryPhone: account.secondaryPhone || '', googleName: account.googleName || '', customerName: account.customerName || '', email: account.googleEmail || '', mobileChangeUsed: !!account.mobileChangeUsed, mobileChangeRequest: account.mobileChangeRequest || {}, savedAddresses: account.savedAddresses || [] },
      serverNow: new Date().toISOString(),
    });
  } catch (err) {
    console.error('POST /api/customers/session/refresh error:', err);
    res.status(500).json({ error: 'Session refresh नहीं हो सका।' });
  }
});

app.patch('/api/customers/profile', pinVerifyLimiter, async (req, res) => {
  try {
    const session = await getVerifiedCustomerSession(req);
    if (!session) return res.status(401).json({ code: 'CUSTOMER_LOGIN_REQUIRED', error: 'कृपया पहले लॉगिन करें।' });
    const customerName = typeof req.body?.customerName === 'string' ? req.body.customerName.trim().slice(0, 100) : '';
    if (customerName.length < 2) return res.status(400).json({ code: 'INVALID_NAME', error: 'नाम कम से कम 2 अक्षरों का होना चाहिए।' });
    await CustomerAccount.updateOne({ phone: session.phone }, { $set: { customerName } });
    const account = await CustomerAccount.findOne({ phone: session.phone }).select('phone secondaryPhone googleName googleEmail customerName mobileChangeUsed mobileChangeRequest savedAddresses').lean();
    res.json({ profile: account });
  } catch (err) {
    console.error('PATCH /api/customers/profile error:', err);
    res.status(500).json({ error: 'Profile update नहीं हो सका।' });
  }
});

app.post('/api/customers/phone-change-request', pinVerifyLimiter, async (req, res) => {
  try {
    const session = await getVerifiedCustomerSession(req);
    if (!session) return res.status(401).json({ code: 'CUSTOMER_LOGIN_REQUIRED', error: 'मोबाइल बदलने के अनुरोध के लिए लॉगिन करें।' });
    const requestedPhone = normalizeIndianPhone(req.body?.phone || '');
    if (!requestedPhone) return res.status(400).json({ code: 'INVALID_PHONE', error: 'सही 10-अंकों का मोबाइल नंबर दें।' });
    if (requestedPhone === session.phone || requestedPhone === session.account.secondaryPhone) return res.status(400).json({ error: 'यह नंबर पहले से इस खाते में दर्ज है।' });
    if (session.account.mobileChangeUsed || session.account.secondaryPhone) return res.status(403).json({ code: 'PHONE_CHANGE_USED', error: 'इस खाते का एक बार वाला मोबाइल बदलाव पहले ही इस्तेमाल हो चुका है।' });
    if (session.account.mobileChangeRequest?.status === 'PENDING') return res.status(409).json({ code: 'PHONE_CHANGE_PENDING', error: 'आपका पिछला नंबर बदलने का अनुरोध Super Admin की जाँच में है।' });
    const ownedElsewhere = await CustomerAccount.exists({ $or: [{ phone: requestedPhone }, { secondaryPhone: requestedPhone }] });
    if (ownedElsewhere) return res.status(409).json({ code: 'PHONE_ALREADY_REGISTERED', error: 'यह नंबर किसी दूसरे HaatLo खाते से जुड़ा है।' });
    const updated = await CustomerAccount.updateOne({ _id: session.account._id, mobileChangeUsed: { $ne: true }, secondaryPhone: { $in: ['', null] }, 'mobileChangeRequest.status': { $ne: 'PENDING' } }, {
      $set: { mobileChangeRequest: { status: 'PENDING', requestedPhone, requestedAt: new Date(), reviewedAt: null, reviewedBy: '', reviewNote: '' } },
    });
    if (!updated.modifiedCount) return res.status(409).json({ code: 'PHONE_CHANGE_RACE', error: 'यह account पहले ही बदल चुका है या अनुरोध pending है। Refresh करके status देखें।' });
    res.status(202).json({ ok: true, status: 'PENDING', requestedPhone });
  } catch (err) {
    if (err?.code === 11000) return res.status(409).json({ code: 'PHONE_ALREADY_REGISTERED', error: 'यह नंबर किसी दूसरे खाते से जुड़ा है।' });
    console.error('POST /api/customers/phone-change-request error:', err);
    res.status(500).json({ error: 'मोबाइल बदलने का अनुरोध सेव नहीं हुआ।' });
  }
});

app.post('/api/customers/logout', async (req, res) => {
  try {
    const session = await getVerifiedCustomerSession(req);
    if (session) await CustomerAccount.updateOne({ _id: session.account._id }, { $inc: { sessionVersion: 1 } });
    res.json({ ok: true });
  } catch (err) {
    console.error('POST /api/customers/logout error:', err);
    res.status(500).json({ error: 'Logout पूरा नहीं हुआ।' });
  }
});

app.post('/api/customers/addresses', pinVerifyLimiter, async (req, res) => {
  try {
    const session = await getVerifiedCustomerSession(req);
    if (!session) return res.status(401).json({ code: 'CUSTOMER_LOGIN_REQUIRED', error: 'कृपया पहले लॉगिन करें।' });
    const label = typeof req.body?.label === 'string' ? req.body.label.trim() : '';
    const address = typeof req.body?.address === 'string' ? req.body.address.trim() : '';
    const lat = req.body?.lat;
    const lng = req.body?.lng;
    const accuracy = req.body?.accuracy === undefined || req.body?.accuracy === null ? 0 : req.body.accuracy;
    if (label.length < 1 || label.length > 32) return res.status(400).json({ error: 'पते का नाम 1 से 32 अक्षरों का होना चाहिए।' });
    if (address.length < 1 || address.length > 250) return res.status(400).json({ error: 'पता 1 से 250 अक्षरों का होना चाहिए।' });
    if (typeof lat !== 'number' || !Number.isFinite(lat) || lat < -90 || lat > 90 || typeof lng !== 'number' || !Number.isFinite(lng) || lng < -180 || lng > 180) return res.status(400).json({ error: 'सही GPS लोकेशन दें।' });
    if (typeof accuracy !== 'number' || !Number.isFinite(accuracy) || accuracy < 0) return res.status(400).json({ error: 'GPS सटीकता मान्य नहीं है।' });
    if (accuracy > 10) return res.status(400).json({ error: 'सटीक लोकेशन के लिए GPS एक्यूरेसी 10 मीटर या उससे कम होनी चाहिए।' });
    const account = await CustomerAccount.findOne({ phone: session.phone }).select('savedAddresses').lean();
    const savedAddresses = Array.isArray(account?.savedAddresses) ? account.savedAddresses : [];
    const nearIndex = savedAddresses.findIndex((a) => Math.abs(Number(a.lat) - lat) < 0.00012 && Math.abs(Number(a.lng) - lng) < 0.00012);
    if (nearIndex >= 0) {
      savedAddresses[nearIndex] = { ...savedAddresses[nearIndex], label, address, lat, lng, accuracy, updatedAt: new Date() };
      await CustomerAccount.updateOne({ phone: session.phone }, { $set: { savedAddresses } });
    } else {
      if (savedAddresses.length >= MAX_SAVED_ADDRESSES) return res.status(400).json({ error: 'आपके अधिकतम 20 पते सेव हैं। नया जोड़ने से पहले एक हटाएँ।' });
      const addResult = await CustomerAccount.updateOne(
        { phone: session.phone, $expr: { $lt: [{ $size: { $ifNull: ['$savedAddresses', []] } }, MAX_SAVED_ADDRESSES] } },
        { $push: { savedAddresses: { label, address, lat, lng, accuracy, updatedAt: new Date() } } }
      );
      if (!addResult.modifiedCount) return res.status(400).json({ error: 'आपके अधिकतम 20 पते सेव हैं। नया जोड़ने से पहले एक हटाएँ।' });
    }
    const refreshed = await CustomerAccount.findOne({ phone: session.phone }).select('savedAddresses').lean();
    res.json({ savedAddresses: refreshed?.savedAddresses || [] });
  } catch (err) {
    console.error('POST /api/customers/addresses error:', err);
    res.status(500).json({ error: 'पता सेव नहीं हो सका।' });
  }
});

app.delete('/api/customers/addresses/:addressId', pinVerifyLimiter, async (req, res) => {
  try {
    const session = await getVerifiedCustomerSession(req);
    if (!session) return res.status(401).json({ code: 'CUSTOMER_LOGIN_REQUIRED', error: 'कृपया पहले लॉगिन करें।' });
    const account = await CustomerAccount.findOne({ phone: session.phone }).select('savedAddresses').lean();
    const addresses = Array.isArray(account?.savedAddresses) ? account.savedAddresses : [];
    const addressId = String(req.params.addressId || '');
    if (!addresses.some((a) => String(a._id) === addressId)) return res.status(404).json({ code: 'SAVED_ADDRESS_NOT_FOUND', error: 'सेव किया गया पता नहीं मिला।' });
    const savedAddresses = addresses.filter((a) => String(a._id) !== addressId);
    await CustomerAccount.updateOne({ phone: session.phone }, { $set: { savedAddresses } });
    res.json({ savedAddresses });
  } catch (err) { console.error('DELETE /api/customers/addresses/:addressId error:', err); res.status(500).json({ error: 'पता हटाया नहीं जा सका।' }); }
});

app.post('/api/customers/password-reset/google/nonce', pinVerifyLimiter, async (req, res) => {
  try {
    const now = new Date();
    await CustomerGoogleRecoveryNonce.deleteMany({ expiresAt: { $lte: now } });
    const nonce = crypto.randomBytes(32).toString('base64url');
    const nonceHash = crypto.createHash('sha256').update(nonce).digest('hex');
    await CustomerGoogleRecoveryNonce.create({ nonceHash, expiresAt: new Date(now.getTime() + 5 * 60 * 1000) });
    res.json({ nonce, expiresInSeconds: 300 });
  } catch (err) {
    console.error('POST /api/customers/password-reset/google/nonce error:', err);
    res.status(500).json({ error: 'Google पुष्टि तैयार नहीं हो सकी। फिर से कोशिश करें।' });
  }
});

app.post('/api/customers/password-reset/google/challenge', pinVerifyLimiter, async (req, res) => {
  try {
    const phone = normalizeIndianPhone(req.body?.phone || '');
    const nonce = String(req.body?.nonce || '');
    const credential = typeof req.body?.credential === 'string' ? req.body.credential : '';
    if (!phone || !nonce || !credential) return res.status(400).json({ code: 'GOOGLE_RECOVERY_FIELDS_REQUIRED', error: 'मोबाइल नंबर और Google पुष्टि आवश्यक है।' });

    const profile = await verifyGoogleIdToken(credential, nonce);
    if (!profile) return res.status(401).json({ code: 'GOOGLE_TOKEN_INVALID', error: 'Google पहचान की पुष्टि नहीं हुई। फिर से कोशिश करें।' });
    const nonceHash = crypto.createHash('sha256').update(nonce).digest('hex');
    const issuedNonce = await CustomerGoogleRecoveryNonce.findOneAndDelete({ nonceHash, expiresAt: { $gt: new Date() } }).lean();
    if (!issuedNonce) return res.status(401).json({ code: 'GOOGLE_NONCE_INVALID', error: 'Google पुष्टि की अवधि समाप्त या इस्तेमाल हो चुकी है। फिर से शुरू करें।' });

    const account = await CustomerAccount.findOne({ $or: [{ phone }, { secondaryPhone: phone }] }).select('phone googleSub').lean();
    if (!account?.googleSub || account.googleSub !== profile.sub) {
      return res.status(403).json({ code: 'GOOGLE_RECOVERY_NOT_AVAILABLE', error: 'यह Google खाता इस HaatLo खाते से मेल नहीं खाया। पुराने खाते वाला Google खाता चुनें या सहायता लें।' });
    }

    const now = new Date();
    await CustomerPasswordResetChallenge.deleteMany({ expiresAt: { $lte: now } });
    await CustomerPasswordResetChallenge.deleteMany({ phone: account.phone, usedAt: null });
    const recoveryToken = crypto.randomBytes(32).toString('base64url');
    const tokenHash = crypto.createHash('sha256').update(recoveryToken).digest('hex');
    await CustomerPasswordResetChallenge.create({
      tokenHash,
      phone: account.phone,
      googleSub: profile.sub,
      expiresAt: new Date(now.getTime() + 10 * 60 * 1000),
    });
    res.json({ recoveryToken, expiresInSeconds: 600, message: 'Google पहचान की पुष्टि हो गई। अब नया पासवर्ड बनाएँ।' });
  } catch (err) {
    console.error('POST /api/customers/password-reset/google/challenge error:', err);
    res.status(500).json({ error: 'Google से पासवर्ड रीसेट शुरू नहीं हो सका।' });
  }
});

app.post('/api/customers/password-reset/google/complete', pinVerifyLimiter, async (req, res) => {
  try {
    const recoveryToken = typeof req.body?.recoveryToken === 'string' ? req.body.recoveryToken.trim() : '';
    const newPassword = typeof req.body?.newPassword === 'string' ? req.body.newPassword : '';
    if (!recoveryToken || recoveryToken.length > 200) return res.status(400).json({ code: 'RECOVERY_TOKEN_INVALID', error: 'Google पुष्टि समाप्त हो गई। फिर से पुष्टि करें।' });
    if (newPassword.length < 8 || newPassword.length > 72) return res.status(400).json({ code: 'PASSWORD_POLICY', error: 'नया पासवर्ड 8 से 72 अक्षरों का रखें।' });

    const tokenHash = crypto.createHash('sha256').update(recoveryToken).digest('hex');
    const challenge = await CustomerPasswordResetChallenge.findOneAndUpdate(
      { tokenHash, usedAt: null, expiresAt: { $gt: new Date() } },
      { $set: { usedAt: new Date() } },
      { returnDocument: 'after' }
    ).lean();
    if (!challenge) return res.status(400).json({ code: 'RECOVERY_TOKEN_INVALID', error: 'Google पुष्टि समाप्त या पहले ही इस्तेमाल हो चुकी है। फिर से पुष्टि करें।' });

    const updated = await CustomerAccount.findOneAndUpdate(
      { phone: challenge.phone, googleSub: challenge.googleSub },
      { $set: { passwordHash: hashCustomerPassword(newPassword) }, $inc: { sessionVersion: 1 } },
      { returnDocument: 'after' }
    ).select('phone').lean();
    await CustomerPasswordResetChallenge.deleteMany({ phone: challenge.phone });
    if (!updated) return res.status(400).json({ code: 'GOOGLE_RECOVERY_NOT_AVAILABLE', error: 'खाता सुरक्षा जानकारी बदल गई है। Google से फिर पुष्टि करें।' });
    res.json({ ok: true, message: 'पासवर्ड बदल गया है। अब नए पासवर्ड से लॉगिन करें।' });
  } catch (err) {
    console.error('POST /api/customers/password-reset/google/complete error:', err);
    res.status(500).json({ error: 'पासवर्ड बदला नहीं जा सका। फिर से कोशिश करें।' });
  }
});

app.post('/api/customers/password-reset/challenge', pinVerifyLimiter, async (req, res) => {
  try {
    const phone = normalizeIndianPhone(req.body?.phone || '');
    const deviceKey = normalizeCustomerDeviceKey(req.body?.deviceKey);
    const account = phone ? await CustomerAccount.findOne({ $or: [{ phone }, { secondaryPhone: phone }] }).select('phone primaryDeviceKey').lean() : null;
    if (!account || !deviceKey || !account.primaryDeviceKey || account.primaryDeviceKey !== deviceKey) return res.status(403).json({ code: 'REGISTERED_DEVICE_REQUIRED', error: 'पासवर्ड रीसेट केवल मूल रजिस्टर्ड डिवाइस पर किया जा सकता है।' });
    const a = crypto.randomInt(2, 10), b = crypto.randomInt(2, 10), answer = String(a + b);
    const challengeId = crypto.randomBytes(18).toString('base64url');
    const now = new Date();
    await CustomerPasswordCaptcha.create({ challengeId, phone: account.phone, deviceKey, answer, attempts: 0, expiresAt: new Date(now.getTime() + 5 * 60 * 1000) });
    res.json({ challengeId, phone: account.phone, question: `${a} + ${b} = ?`, expiresInSeconds: 300 });
  } catch (err) { console.error('POST /api/customers/password-reset/challenge error:', err); res.status(500).json({ error: 'सिक्योरिटी कोड नहीं बन पाया।' }); }
});

app.post('/api/customers/password-reset', pinVerifyLimiter, async (req, res) => {
  try {
    const phone = normalizeIndianPhone(req.body?.phone || '');
    const deviceKey = normalizeCustomerDeviceKey(req.body?.deviceKey);
    const challengeId = String(req.body?.challengeId || '');
    const newPassword = typeof req.body?.newPassword === 'string' ? req.body.newPassword : '';
    if (!phone || !deviceKey || !/^[A-Za-z0-9_-]{20,80}$/.test(challengeId)) return res.status(400).json({ code: 'CAPTCHA_EXPIRED', error: 'सिक्योरिटी कोड समाप्त हो गया है; नया कोड लें।' });
    if (newPassword.length < 8 || newPassword.length > 72) return res.status(400).json({ code: 'PASSWORD_POLICY', error: 'नया पासवर्ड कम से कम 8 अक्षरों का रखें।' });
    const challenge = await CustomerPasswordCaptcha.findOneAndUpdate(
      { challengeId, phone, deviceKey, expiresAt: { $gt: new Date() }, attempts: { $lt: 5 } },
      { $inc: { attempts: 1 } },
      { returnDocument: 'after' }
    ).select('+answer attempts phone deviceKey challengeId expiresAt').lean();
    if (!challenge) return res.status(400).json({ code: 'CAPTCHA_EXPIRED', error: 'सिक्योरिटी कोड समाप्त हो गया है; नया कोड लें।' });
    if (String(req.body?.captchaAnswer || '').trim() !== challenge.answer) {
      if (challenge.attempts >= 5) await CustomerPasswordCaptcha.deleteOne({ _id: challenge._id });
      return res.status(400).json({ code: 'CAPTCHA_INVALID', error: 'सिक्योरिटी कोड सही नहीं है।' });
    }
    const account = await CustomerAccount.findOne({ phone: challenge.phone, primaryDeviceKey: deviceKey }).select('_id').lean();
    if (!account) return res.status(403).json({ code: 'REGISTERED_DEVICE_REQUIRED', error: 'मूल डिवाइस की पुष्टि नहीं हुई।' });
    const consumed = await CustomerPasswordCaptcha.findOneAndDelete({ _id: challenge._id, attempts: challenge.attempts, expiresAt: { $gt: new Date() } }).select('+answer').lean();
    if (!consumed) return res.status(400).json({ code: 'CAPTCHA_INVALID', error: 'सिक्योरिटी कोड पहले ही इस्तेमाल हो चुका है; नया कोड लें।' });
    await CustomerAccount.updateOne({ _id: account._id }, { $set: { passwordHash: hashCustomerPassword(newPassword) }, $inc: { sessionVersion: 1 } });
    res.json({ ok: true, message: 'पासवर्ड बदल गया है।' });
  } catch (err) { console.error('POST /api/customers/password-reset error:', err); res.status(500).json({ error: 'पासवर्ड रीसेट नहीं हो सका।' }); }
});

// ----------------------------------------------------------------------------
// 4B. CUSTOMER 4-DIGIT PRIVACY PIN ROUTES (Option 2)
// ----------------------------------------------------------------------------

app.get('/api/customers/pin-status', orderLookupLimiter, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone(req.query.phone || '');
    if (!cleanPhone) {
      return res.status(400).json({ code: 'INVALID_PHONE', error: 'Valid 10-digit phone number is required.' });
    }
    const account = await CustomerAccount.findOne({ $or: [{ phone: cleanPhone }, { secondaryPhone: cleanPhone }] }).select('phone secondaryPhone pinHash lockedUntil').lean();
    const sessionPhone = await getVerifiedPinSessionPhone(req);
    const now = new Date();
    res.json({
      phone: cleanPhone,
      hasPin: !!(account && account.pinHash),
      verified: sessionPhone === account?.phone && [account?.phone, account?.secondaryPhone].includes(cleanPhone),
      pinLocked: !!(account && account.lockedUntil && new Date(account.lockedUntil) > now),
      lockedUntil: account && account.lockedUntil ? account.lockedUntil : null,
      serverNow: now.toISOString(),
    });
  } catch (err) {
    console.error('GET /api/customers/pin-status error:', err);
    res.status(500).json({ error: 'Failed to check PIN status.' });
  }
});

app.post('/api/customers/verify-pin', pinVerifyLimiter, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone((req.body && req.body.phone) || '');
    const cleanPin = normalizeCustomerPin(req.body && req.body.pin);
    if (!cleanPhone) {
      return res.status(400).json({ code: 'INVALID_PHONE', error: 'Valid 10-digit phone number is required.' });
    }
    if (!cleanPin) {
      return res.status(400).json({ code: 'INVALID_PIN', error: 'Please enter a valid 4-digit PIN.' });
    }
    const account = await CustomerAccount.findOne({ $or: [{ phone: cleanPhone }, { secondaryPhone: cleanPhone }] }).lean();
    if (!account || !account.pinHash) {
      return res.status(404).json({ code: 'PIN_NOT_SET', error: 'PIN is not set for this number yet. Please set a PIN while placing your order.', hasPin: false });
    }
    if (account.lockedUntil && new Date(account.lockedUntil) > new Date()) {
      return res.status(429).json({
        code: 'PIN_LOCKED',
        error: 'PIN is temporarily locked due to too many wrong attempts. Please try again in a few minutes or ask the shopkeeper to reset it.',
        lockedUntil: account.lockedUntil,
      });
    }
    if (!verifyCustomerPin(cleanPin, account.pinHash)) {
      const failRes = await recordPinFailure(account);
      if (failRes.lockedUntil && new Date(failRes.lockedUntil) > new Date()) {
        return res.status(429).json({
          code: 'PIN_LOCKED',
          error: 'Wrong PIN too many times. PIN is locked for 15 minutes. Please ask the shopkeeper to reset it if you forgot.',
          lockedUntil: failRes.lockedUntil,
        });
      }
      return res.status(401).json({ code: 'PIN_MISMATCH', error: 'Wrong 4-digit PIN. Please try again.' });
    }
    await CustomerAccount.updateOne(
      { _id: account._id },
      { $set: { failedAttempts: 0, lockedUntil: null, lastVerifiedAt: new Date() } }
    );
    const token = createCustomerPinSessionToken(account.phone, account.pinHash);
    res.json({ token, phone: cleanPhone, hasPin: true, serverNow: new Date().toISOString() });
  } catch (err) {
    console.error('POST /api/customers/verify-pin error:', err);
    res.status(500).json({ error: 'Failed to verify PIN.' });
  }
});

app.post('/api/customers/set-pin', pinVerifyLimiter, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone((req.body && req.body.phone) || '');
    const cleanPin = normalizeCustomerPin(req.body && req.body.pin);
    const cleanName = req.body && typeof req.body.customerName === 'string' ? req.body.customerName.trim().slice(0, 100) : '';
    if (!cleanPhone) {
      return res.status(400).json({ code: 'INVALID_PHONE', error: 'Valid 10-digit phone number is required.' });
    }
    if (!cleanPin) {
      return res.status(400).json({ code: 'INVALID_PIN', error: 'PIN must be exactly 4 digits.' });
    }
    const existing = await CustomerAccount.findOne({ phone: cleanPhone }).lean();
    if (existing && existing.pinHash) {
      return res.status(400).json({ code: 'PIN_ALREADY_SET', error: 'PIN is already set for this number. Use Change PIN or ask the shopkeeper to reset it.', hasPin: true });
    }
    const priorOrders = await Order.find({ phone: cleanPhone }).sort({ createdAt: -1 }).limit(25).select('accessToken').lean();
    if (priorOrders.length > 0) {
      const tokenSet = extractOrderTokenSet(req);
      const hasDeviceProof = priorOrders.some((o) => hasValidOrderToken(o, tokenSet));
      if (!hasDeviceProof) {
        return res.status(403).json({
          code: 'PIN_CLAIM_REQUIRES_DEVICE_PROOF',
          error: 'This number already has past orders. For safety, use your original device or ask the shopkeeper to reset your PIN.',
        });
      }
    }
    const newPinHash = hashCustomerPin(cleanPin);
    let updated;
    try {
      updated = await CustomerAccount.create({ phone: cleanPhone, pinHash: newPinHash,
        pinCipher: encryptCustomerPinForAdmin(cleanPin), customerName: cleanName,
        failedAttempts: 0, lockedUntil: null, lastVerifiedAt: new Date() });
    } catch (err) {
      if (err.code === 11000) return res.status(409).json({ code: 'PIN_ALREADY_SET', error: 'PIN already set; verify it and try again.' });
      throw err;
    }
    const token = createCustomerPinSessionToken(cleanPhone, updated.pinHash);
    res.status(201).json({ token, phone: cleanPhone, hasPin: true, serverNow: new Date().toISOString() });
  } catch (err) {
    console.error('POST /api/customers/set-pin error:', err);
    res.status(500).json({ error: 'Failed to set PIN.' });
  }
});

app.post('/api/customers/change-pin', pinVerifyLimiter, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone((req.body && req.body.phone) || '');
    const oldPin = normalizeCustomerPin(req.body && req.body.oldPin);
    const newPin = normalizeCustomerPin(req.body && req.body.newPin);
    if (!cleanPhone) {
      return res.status(400).json({ code: 'INVALID_PHONE', error: 'Valid 10-digit phone number is required.' });
    }
    if (!oldPin || !newPin) {
      return res.status(400).json({ code: 'INVALID_PIN', error: 'Both old PIN and new PIN must be exactly 4 digits.' });
    }
    const account = await CustomerAccount.findOne({ $or: [{ phone: cleanPhone }, { secondaryPhone: cleanPhone }] }).lean();
    if (!account || !account.pinHash) {
      return res.status(404).json({ code: 'PIN_NOT_SET', error: 'PIN is not set for this number yet.', hasPin: false });
    }
    if (account.lockedUntil && new Date(account.lockedUntil) > new Date()) {
      return res.status(429).json({
        code: 'PIN_LOCKED',
        error: 'PIN is temporarily locked due to too many wrong attempts. Please try again in a few minutes or ask the shopkeeper to reset it.',
        lockedUntil: account.lockedUntil,
      });
    }
    if (!verifyCustomerPin(oldPin, account.pinHash)) {
      const failRes = await recordPinFailure(account);
      if (failRes.lockedUntil && new Date(failRes.lockedUntil) > new Date()) {
        return res.status(429).json({
          code: 'PIN_LOCKED',
          error: 'Wrong PIN too many times. PIN is locked for 15 minutes. Please ask the shopkeeper to reset it if you forgot.',
          lockedUntil: failRes.lockedUntil,
        });
      }
      return res.status(401).json({ code: 'PIN_MISMATCH', error: 'Old PIN is incorrect. Please try again.' });
    }
    const newPinHash = hashCustomerPin(newPin);
    await CustomerAccount.updateOne(
      { _id: account._id },
      {
        $set: {
          pinHash: newPinHash,
          pinCipher: encryptCustomerPinForAdmin(newPin),
          failedAttempts: 0,
          lockedUntil: null,
          lastVerifiedAt: new Date(),
        },
      }
    );
    const token = createCustomerPinSessionToken(account.phone, newPinHash);
    res.json({ token, phone: cleanPhone, hasPin: true, serverNow: new Date().toISOString() });
  } catch (err) {
    console.error('POST /api/customers/change-pin error:', err);
    res.status(500).json({ error: 'Failed to change PIN.' });
  }
});

// ----------------------------------------------------------------------------
// 5. ADMIN AUTHENTICATION & PROTECTED DASHBOARD ROUTES
// ----------------------------------------------------------------------------

const staffLoginRateLimiter = createRateLimiter({
  max: 20,
  windowMs: 10 * 60 * 1000,
  errorMessage: 'बहुत बार लॉगिन का प्रयास हुआ है। कृपया कुछ देर बाद फिर कोशिश करें।',
});

app.post('/api/admin/login', staffLoginRateLimiter, (req, res) => {
  const clientIp = req.ip || 'unknown';
  const rateCheck = checkLoginRateLimit(clientIp);
  if (!rateCheck.allowed) {
    return res.status(429).json({
      error: `Too many failed attempts. Try again in ${rateCheck.retryAfterSec} seconds.`,
    });
  }

  const configuredPassword = process.env.ADMIN_PASSWORD;
  if (!configuredPassword) {
    return res.status(503).json({
      error: 'ADMIN_PASSWORD environment variable is not set on Render.',
    });
  }

  const { password } = req.body || {};
  if (typeof password !== 'string' || !password) {
    return res.status(400).json({ error: 'Password is required.' });
  }

  if (!safeCompareStrings(password, configuredPassword)) {
    recordFailedLogin(clientIp);
    return res.status(401).json({ error: 'Incorrect password.' });
  }

  clearFailedLogins(clientIp);
  const token = createAuthToken({ role: 'SUPER_ADMIN', shopId: null });
  res.json({ token, role: 'SUPER_ADMIN', expiresInSeconds: 24 * 60 * 60 });
});

app.post('/api/vendor/login', staffLoginRateLimiter, async (req, res) => {
  try {
    const clientIp = req.ip || 'unknown';
    const rateCheck = checkLoginRateLimit(clientIp);
    if (!rateCheck.allowed) {
      return res.status(429).json({
        error: `Too many failed attempts. Try again in ${rateCheck.retryAfterSec} seconds.`,
      });
    }

    const cleanPhone = normalizeIndianPhone(String(req.body?.phone || ''));
    const password = typeof req.body?.password === 'string' ? req.body.password : '';
    if (!cleanPhone || !password) {
      return res.status(400).json({ error: 'Valid 10-digit registered mobile number and password are required.' });
    }

    const shop = await Shop.findOne({ ownerPhone: cleanPhone }).populate('villageId', 'nameHi nameEn slug').lean();
    if (!shop || !verifyVendorPassword(password, shop.passwordHash)) {
      recordFailedLogin(clientIp);
      return res.status(401).json({ error: 'Invalid mobile number or password.' });
    }
    if (!shop.isApproved) {
      return res.status(403).json({ error: 'Your shop account is suspended. Please contact Super Admin.' });
    }

    clearFailedLogins(clientIp);
    const vendorSessionId = crypto.randomBytes(32).toString('hex');
    await Shop.updateOne({ _id: shop._id }, { $set: { activeVendorSessionId: vendorSessionId } });
    const token = createAuthToken({ role: 'VENDOR', shopId: String(shop._id), vendorSessionId });
    res.json({
      token,
      role: 'VENDOR',
      shopId: String(shop._id),
      expiresInSeconds: 24 * 60 * 60,
      shop: {
        _id: String(shop._id),
        nameHi: shop.nameHi,
        nameEn: shop.nameEn,
        slug: shop.slug,
        ownerName: shop.ownerName || '',
        ownerPhone: shop.ownerPhone,
        villageNameHi: shop.villageId?.nameHi || '',
        villageNameEn: shop.villageId?.nameEn || '',
        platformFeePerOrder: Number(shop.platformFeePerOrder || 0),
        orderFeeBands: Array.isArray(shop.orderFeeBands) ? shop.orderFeeBands : [],
        walletBalance: Number(shop.walletBalance || 0),
        walletMinLimit: Number(shop.walletMinLimit ?? 0),
        isWalletPaused: isShopWalletPaused(shop),
      },
    });
  } catch (err) {
    console.error('POST /api/vendor/login error:', err);
    res.status(500).json({ error: 'Failed to log in.' });
  }
});

app.get('/api/vendor/session-check', requireAdmin, (req, res) => {
  if (!req.admin || req.admin.role !== 'VENDOR') return res.status(403).json({ error: 'Vendor session required.' });
  res.json({ ok: true, shopId: String(req.scopedShopId) });
});

app.get('/api/admin/verify', requireAdmin, (req, res) => {
  const s = req.scopedShop;
  res.json({
    valid: true,
    role: req.admin.role,
    shopId: String(req.scopedShopId),
    shop: s
      ? {
          _id: String(s._id),
          nameHi: s.nameHi,
          nameEn: s.nameEn,
          slug: s.slug,
          shopType: normalizeShopType(s.shopType),
          ownerName: s.ownerName || '',
          ownerPhone: s.ownerPhone || '',
          villageId: s.villageId ? String(s.villageId._id || s.villageId) : '',
          villageNameHi: s.villageId?.nameHi || '',
          villageNameEn: s.villageId?.nameEn || '',
          isDefault: Boolean(s.isDefault),
          isOpen: Boolean(s.isOpen),
          isApproved: Boolean(s.isApproved),
          platformFeePerOrder: Number(s.platformFeePerOrder || 0),
          orderFeeBands: Array.isArray(s.orderFeeBands) ? s.orderFeeBands : [],
          walletBalance: Number(s.walletBalance || 0),
          walletMinLimit: Number(s.walletMinLimit ?? 0),
          isWalletPaused: isShopWalletPaused(s),
          totalOrdersDelivered: Number(s.totalOrdersDelivered || 0),
          totalPlatformFeesPaid: Number(s.totalPlatformFeesPaid || 0),
        }
      : null,
  });
});

app.get('/api/vendor/wallet', requireAdmin, async (req, res) => {
  try {
    const [shop, transactions] = await Promise.all([
      Shop.findById(req.scopedShopId).populate('villageId', 'nameHi nameEn').lean(),
      WalletTransaction.find({ shopId: req.scopedShopId }).sort({ createdAt: -1 }).limit(100).lean(),
    ]);
    if (!shop) return res.status(404).json({ error: 'Shop not found.' });
    res.json({
      wallet: {
        shopId: String(shop._id),
        shopNameHi: shop.nameHi,
        shopNameEn: shop.nameEn,
        villageNameHi: shop.villageId?.nameHi || '',
        villageNameEn: shop.villageId?.nameEn || '',
        balance: Number(shop.walletBalance || 0),
        platformFeePerOrder: Number(shop.platformFeePerOrder || 0),
        orderFeeBands: Array.isArray(shop.orderFeeBands) ? shop.orderFeeBands : [],
        walletMinLimit: Number(shop.walletMinLimit ?? 0),
        isWalletPaused: isShopWalletPaused(shop),
        totalOrdersDelivered: Number(shop.totalOrdersDelivered || 0),
        totalPlatformFeesPaid: Number(shop.totalPlatformFeesPaid || 0),
      },
      transactions,
    });
  } catch (err) {
    console.error('GET /api/vendor/wallet error:', err);
    res.status(500).json({ error: 'Failed to load wallet ledger.' });
  }
});

// --- LIVE ORDERS MANAGEMENT ---

function maskOrderForAdmin(ord, isSuperAdmin) {
  if (!isSuperAdmin && ord.status === 'Pending') {
    const p = String(ord.phone || '');
    const maskedPhone = p.length >= 6 ? `${p.slice(0, 4)}••••${p.slice(-2)}` : '••••••••••';
    const areaLabel = ord.villageNameHi || ord.villageNameEn || 'क्षेत्र';
    return {
      ...ord,
      contactMasked: true,
      customerName: 'ग्राहक की जानकारी Accept के बाद दिखेगी',
      phone: maskedPhone,
      address: `🔒 ${areaLabel} — पूरा पता, फ़ोन व GPS देखने के लिए ऑर्डर स्वीकार (Accept) करें`,
      gpsLocation: ord.gpsLocation
        ? {
            lat: null,
            lng: null,
            mapLink: '',
            accuracy: ord.gpsLocation.accuracy ?? null,
            pinAdjusted: Boolean(ord.gpsLocation.pinAdjusted),
            masked: true,
          }
        : undefined,
    };
  }
  return { ...ord, contactMasked: false };
}

app.get('/api/admin/orders', requireAdmin, async (req, res) => {
  try {
    const now = new Date();
    const activeScheduled = await Order.find({
      shopId: req.scopedShopId,
      status: { $in: ['Pending', 'Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery'] },
      $or: [
        { 'statusSchedule.updatedAt': { $ne: null } },
        { 'statusSchedule.cookingAt': { $ne: null } },
        { 'statusSchedule.outForDeliveryAt': { $ne: null } },
        { 'statusSchedule.deliveredAt': { $ne: null } },
      ],
    }).lean();
    for (const ord of activeScheduled) {
      await applyScheduledOrderTransition(ord, now);
    }

    const allowedFilterStatuses = ['Pending', 'Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery', 'Delivered', 'Cancelled'];
    const filter = { shopId: req.scopedShopId };
    if (typeof req.query.status === 'string' && req.query.status !== 'All') {
      if (!allowedFilterStatuses.includes(req.query.status)) {
        return res.status(400).json({ error: 'Invalid status filter.' });
      }
      filter.status = req.query.status;
    }
    const [orders, blockedDocs] = await Promise.all([
      Order.find(filter).sort({ createdAt: -1 }).limit(300).lean(),
      BlockedNumber.find({ $or: [{ shopId: null }, { shopId: req.scopedShopId }] }).select('phone').lean(),
    ]);
    const isSuperAdmin = req.admin && req.admin.role === 'SUPER_ADMIN';
    const sanitizedOrders = orders.map((rawOrd) => {
      const { accessToken: _omitToken, ...ord } = rawOrd;
      return maskOrderForAdmin(ord, isSuperAdmin);
    });
    const blockedSet = [...new Set(blockedDocs.map((b) => b.phone))];
    res.json({ orders: sanitizedOrders, blockedNumbers: blockedSet, serverNow: now.toISOString() });
  } catch (err) {
    console.error('GET /api/admin/orders error:', err);
    res.status(500).json({ error: 'Failed to load orders.' });
  }
});

app.post('/api/admin/orders', requireAdmin, async (req, res) => {
  let committedStockDecrements = [];
  try {
    const { customerName, phone, address, customerNote, items, deliveryChargeOverride, status, adminNote } =
      req.body || {};
    if (deliveryChargeOverride !== undefined && deliveryChargeOverride !== null && String(deliveryChargeOverride).trim() !== '') {
      return res.status(400).json({ code: 'MANUAL_ORDER_CONFIGURED_BILLING', error: 'मैनुअल ऑर्डर में delivery override नहीं है; कॉन्फ़िगर billing slabs लागू होंगे।' });
    }
    if (status !== undefined && status !== 'Pending') {
      return res.status(400).json({ code: 'MANUAL_ORDER_PENDING_ONLY', error: 'मैनुअल / फ़ोन ऑर्डर हमेशा Pending स्थिति से बनेंगे।' });
    }
    const cleanName = typeof customerName === 'string' ? customerName.trim() : '';
    const cleanPhone = normalizeIndianPhone(phone);
    const cleanAddress = typeof address === 'string' ? address.trim() : '';

    if (cleanName.length < 2 || !cleanPhone || cleanAddress.length < 2) {
      return res.status(400).json({ error: 'Valid customer name, 10-digit Indian phone, and address are required.' });
    }

    const itemResult = await prepareOrderItems(items, false, req.scopedShopId);
    if (itemResult.error) {
      return res.status(400).json({ error: itemResult.error });
    }
    const { orderItems, subtotal, totalMakingCost, stockDecrements } = itemResult;

    const shop = req.scopedShop;
    const brand = await getBrandConfig();
    const settings = mapShopToStoreSettings(shop, shop.villageId, brand);
    // Ignore client-supplied totals/overrides; manual orders use the same configured bands.
    const pricing = computeOrderBillCharges(subtotal, settings, { discountAmount: 0 });
    if (pricing.error) return res.status(400).json({ code: pricing.errorCode, error: pricing.error });
    const deliveryCharge = pricing.deliveryCharge;
    const baseDeliveryCharge = pricing.baseDeliveryCharge;
    const customerPlatformFee = pricing.customerPlatformFee;
    const customerPlatformFeeMrp = pricing.customerPlatformFeeMrp;
    const totalAmount = pricing.totalAmount;
    const orderPlatformFee = calculateShopOrderPlatformFee(shop, Math.max(0, subtotal - Number(pricing.discountAmount || 0)));
    // Phone orders must enter the same audited workflow as website orders.
    const initialStatus = 'Pending';
    const stockCommit = await commitStockDecrements(stockDecrements, false);
    committedStockDecrements = stockCommit.applied || [];
    const randomSuffix = crypto.randomInt(100000, 999999);

    const newOrder = await Order.create({
      orderNumber: `PH-${Date.now().toString().slice(-4)}${randomSuffix}`,
      accessToken: crypto.randomBytes(16).toString('hex'),
      shopId: shop._id,
      shopType: normalizeShopType(shop.shopType),
      villageId: shop.villageId ? shop.villageId._id || shop.villageId : null,
      shopNameHi: shop.nameHi || '',
      shopNameEn: shop.nameEn || '',
      villageNameHi: shop.villageId?.nameHi || '',
      villageNameEn: shop.villageId?.nameEn || '',
      platformFee: orderPlatformFee,
      platformFeeDeducted: false,
      customerName: cleanName,
      phone: cleanPhone,
      address: cleanAddress,
      customerNote: customerNote ? String(customerNote).trim().slice(0, 200) : '',
      items: orderItems,
      subtotal,
      discountAmount: 0,
      packagingCharge: pricing.packagingCharge || 0,
      handlingFee: pricing.handlingFee || 0,
      smallCartFee: 0,
      customerPlatformFee,
      customerPlatformFeeMrp,
      deliveryCharge,
      baseDeliveryCharge,
      totalAmount,
      billingBandId: pricing.bandId || '',
      feeBreakdown: pricing.feeBreakdown || [],
      totalMakingCost,
      paymentMethod: 'COD',
      paymentCollectedMode: initialStatus === 'Delivered' ? 'Cash' : 'Pending',
      source: 'Phone',
      adminNote: adminNote ? String(adminNote).trim() : '',
      status: initialStatus,
    });
    committedStockDecrements = [];
    if (initialStatus === 'Delivered') {
      await settleOrderPlatformFee(newOrder._id, 'Delivered').catch(() => {});
      await Shop.updateOne({ _id: shop._id }, { $inc: { totalOrdersDelivered: 1 } }).catch(() => {});
    }

    res.status(201).json({ order: newOrder });
  } catch (err) {
    for (const dec of committedStockDecrements) {
      await restoreSingleStockEntry(dec).catch(() => {});
    }
    if (committedStockDecrements.length > 0) invalidatePublicReadCache();
    console.error('POST /api/admin/orders error:', err);
    res.status(500).json({ error: 'Failed to create manual phone order.' });
  }
});

app.post('/api/admin/orders/:id/send-to-rider', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const order = await Order.findOne({ _id: req.params.id, shopId: req.scopedShopId }).lean();
    if (!order) return res.status(404).json({ error: 'Order not found.' });
    if (!['Accepted', 'Cooking', 'Packing', 'Ready for Pickup'].includes(order.status)) {
      return res.status(409).json({ code: 'NOT_BROADCASTABLE', error: 'राइडर को भेजने से पहले ऑर्डर Accept करें।' });
    }
    const shop = await Shop.findById(order.shopId).select('villageId nameHi').lean();
    const assignedRiderId = order.assignedRider?.riderId || null;
    if (assignedRiderId) {
      const rider = await Rider.findOne({ _id: assignedRiderId, isActive: { $ne: false } }).select('_id').lean();
      if (!rider) return res.status(409).json({ code: 'RIDER_INACTIVE', error: 'चुना हुआ राइडर सक्रिय नहीं है।' });
      dispatchWebPushFilter({ role: 'RIDER', riderId: rider._id }, {
        type: 'RIDER_ORDER', orderNumber: order.orderNumber, amount: order.totalAmount,
        title: `🛵 ${order.orderNumber} पिकअप के लिए तैयार`,
        body: `${shop?.nameHi || 'दुकान'} का ऑर्डर ऐप में देखें और दुकान से सामान लेकर Out for Delivery दबाएँ।`,
        url: '/?openRider=1', tag: `rider-order-${order.orderNumber}`, requireInteraction: true,
        vibrate: [600, 150, 600, 150, 800],
      }, { urgency: 'high', ttl: 43200 }).catch(() => {});
      return res.json({ ok: true, status: order.status, notifiedRiders: 1, mode: 'ASSIGNED' });
    }
    if (!shop?.villageId) return res.status(409).json({ code: 'ZONE_UNAVAILABLE', error: 'दुकान का क्षेत्र सेट नहीं है।' });
    const updated = await Order.findOneAndUpdate(
      { _id: order._id, shopId: req.scopedShopId, status: order.status, $or: [{ 'assignedRider.riderId': null }, { assignedRider: null }] },
      { $set: { riderPoolBroadcastAt: new Date() } },
      { returnDocument: 'after' }
    ).lean();
    if (!updated) return res.status(409).json({ error: 'ऑर्डर बदल चुका है या राइडर असाइन हो गया है; रिफ्रेश करें।' });
    const onlinePoolRiderIds = await Rider.find({ isPoolRider: true, isActive: { $ne: false }, isOnline: true, villageId: shop.villageId }).distinct('_id');
    if (onlinePoolRiderIds.length) {
      await dispatchWebPushFilter({ role: 'RIDER', riderId: { $in: onlinePoolRiderIds } }, {
        type: 'RIDER_ORDER', orderNumber: updated.orderNumber, amount: updated.totalAmount,
        voiceTextHi: `ध्यान दीजिए! ${shop.nameHi || 'दुकान'} से नया ज़ोन ऑर्डर है। सबसे पहले Claim करें।`,
        title: `🛵 ज़ोन पूल ऑर्डर • ${shop.nameHi || 'दुकान'}`,
        body: `ऑर्डर ${updated.orderNumber} • डिलीवरी कमाई ₹${Number(updated.deliveryCharge || 0)} • सबसे पहले Claim करें।`,
        url: '/?openRider=1', tag: `pool-order-${updated.orderNumber}`, requireInteraction: true,
        vibrate: [600, 150, 600, 150, 800, 180, 1000],
      }, { urgency: 'high', ttl: 3600 });
    }
    res.json({ ok: true, status: updated.status, notifiedRiders: onlinePoolRiderIds.length, mode: 'ZONE_POOL' });
  } catch (err) {
    console.error('POST /api/admin/orders/:id/send-to-rider error:', err);
    res.status(500).json({ error: 'ऑर्डर राइडर को भेजा नहीं जा सका।' });
  }
});

app.patch('/api/admin/orders/:id/status', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const allowedStatuses = ['Pending', 'Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery', 'Delivered', 'Cancelled'];
    const { status, adminNote, paymentCollectedMode, riderId, deliveryCode } = req.body || {};

    const existingOrder = await Order.findOne({ _id: req.params.id, shopId: req.scopedShopId }).select('+deliveryCodeEnc').lean();
    if (!existingOrder) {
      return res.status(404).json({ error: 'Order not found.' });
    }

    // ANTI-FRAUD LOCKS FOR SHOPKEEPERS (VENDOR):
    // 1. Once an order is Delivered, VENDOR cannot cancel or revert it.
    // 2. Until a Pending order is Accepted or Rejected, rider assignment is blocked.
    // 3. Once a Website order is Accepted & its platform fee is deducted (Accepted / Cooking / Out for Delivery),
    //    VENDOR can move it forward (-> Cooking -> Out for Delivery -> Delivered) but CANNOT revert to Pending or Cancel
    //    to reclaim the fee or dodge fee collection after unlocking customer Phone + GPS.
    // Only SUPER_ADMIN can reverse/cancel a settled order if a genuine dispute occurs.
    const isSuperAdmin = req.admin && req.admin.role === 'SUPER_ADMIN';
    if (!isSuperAdmin && existingOrder.status === 'Pending' && riderId !== undefined && status === undefined) {
      return res.status(403).json({
        code: 'ACCEPT_REQUIRED_BEFORE_RIDER',
        error: 'राइडर चुनने से पहले कृपया ऑर्डर को स्वीकार (Accept) या अस्वीकार (Reject) करें।',
      });
    }
    if (!isSuperAdmin && existingOrder.status === 'Delivered') {
      if (status !== undefined && status !== 'Delivered') {
        return res.status(403).json({
          code: 'DELIVERED_ORDER_LOCKED',
          error:
            'डिलीवर्ड ऑर्डर को रद्द या वापस नहीं बदला जा सकता (डिलीवरी के बाद ऑर्डर लॉक हो जाता है)। सहायता के लिए सुपर एडमिन से संपर्क करें। (Delivered orders cannot be cancelled or reverted by shopkeepers.)',
        });
      }
    }
    if (!isSuperAdmin && ['Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery'].includes(existingOrder.status)) {
      if (status === 'Pending' || status === 'Cancelled') {
        return res.status(403).json({
          code: 'ACCEPTED_ORDER_LOCKED',
          error:
            'ऑर्डर स्वीकार करने के बाद ग्राहक का फ़ोन/लोकेशन खुल जाता है और प्लेटफ़ॉर्म फ़ीस कट जाती है — अब दुकानदार इसे Pending या Cancelled नहीं कर सकता। किसी विवाद के लिए सुपर एडमिन से संपर्क करें।',
        });
      }
    }
    if (!isSuperAdmin && existingOrder.status === 'Cancelled' && existingOrder.cancelledBy === 'Customer') {
      if (status !== undefined && status !== 'Cancelled') {
        return res.status(403).json({
          code: 'CUSTOMER_CANCELLED_LOCKED',
          error:
            'ग्राहक ने 5 मिनट के भीतर यह ऑर्डर रद्द कर दिया था — इसे दोबारा चालू नहीं किया जा सकता। (Customer-cancelled orders cannot be reopened by shopkeepers.)',
        });
      }
    }

    const updateDoc = {};
    if (status !== undefined) {
      if (!allowedStatuses.includes(status)) {
        return res.status(400).json({ error: 'Invalid order status.' });
      }
      const shopType = normalizeShopType(req.scopedShop && req.scopedShop.shopType);
      const isFoodCategory = shopType === 'FOOD_BAKERY';
      if ((status === 'Cooking' && !isFoodCategory) || (status === 'Packing' && isFoodCategory)) {
        return res.status(400).json({ code: 'CATEGORY_STATUS_MISMATCH', error: isFoodCategory ? 'इस दुकान के लिए Cooking स्थिति इस्तेमाल करें।' : 'इस दुकान के लिए Packing स्थिति इस्तेमाल करें।' });
      }
      if (!isSuperAdmin) {
        const prepStatus = isFoodCategory ? 'Cooking' : 'Packing';
        const validNext = status === existingOrder.status
          ? true
          : status === 'Cancelled'
          ? existingOrder.status === 'Pending'
          : status === 'Accepted'
          ? existingOrder.status === 'Pending'
          : status === prepStatus
          ? existingOrder.status === 'Accepted'
          : status === 'Ready for Pickup'
          ? ['Accepted', 'Cooking', 'Packing'].includes(existingOrder.status)
          : status === 'Out for Delivery'
          ? ['Accepted', 'Cooking', 'Packing', 'Ready for Pickup'].includes(existingOrder.status) && !existingOrder.assignedRider?.riderId
          : status === 'Delivered'
          ? existingOrder.status === 'Out for Delivery' && !existingOrder.assignedRider?.riderId
          : status === existingOrder.status;
        if (!validNext) return res.status(409).json({ code: 'INVALID_ORDER_TRANSITION', error: 'इस स्थिति से चुनी गई स्थिति पर जाना अनुमत नहीं है। पहले निर्धारित workflow पूरा करें।' });
      }
      // Vendors may skip optional Cooking/Packing and mark direct/self delivery as Out for Delivery.
      // Pool broadcasting is handled by the dedicated rider-dispatch endpoint.
      if (status === 'Delivered' && !isSuperAdmin && existingOrder.status !== 'Delivered') {
        if (existingOrder.assignedRider?.riderId) {
          return res.status(403).json({ code: 'RIDER_ASSIGNED', error: 'इस ऑर्डर का राइडर असाइन है; डिलीवरी राइडर ऐप से पूरी करें।' });
        }
        if (existingOrder.deliveryCodeRequired) {
          const now = Date.now();
          if (existingOrder.deliveryCodeBlocked) return res.status(423).json({ code: 'CODE_BLOCKED', error: 'बहुत बार गलत PIN डाला गया। Super Admin से संपर्क करें।' });
          if (existingOrder.deliveryCodeLockedUntil && new Date(existingOrder.deliveryCodeLockedUntil).getTime() > now) {
            return res.status(429).json({ code: 'CODE_LOCKED', error: 'गलत प्रयासों के कारण PIN अस्थायी रूप से लॉक है।', retryAfterSec: Math.ceil((new Date(existingOrder.deliveryCodeLockedUntil).getTime() - now) / 1000) });
          }
          const enteredCode = normalizeDeliveryCode(deliveryCode);
          const expectedCode = decryptCustomerPinForAdmin(existingOrder.deliveryCodeEnc);
          if (!enteredCode || !expectedCode) return res.status(400).json({ code: 'CODE_REQUIRED', error: 'डिलीवरी पूरी करने के लिए ग्राहक का 4-अंकों का PIN दर्ज करें।' });
          const attempt = await reserveDeliveryCodeAttempt({ _id: existingOrder._id, status: 'Out for Delivery' }, now);
          if (!attempt) {
            const current = await Order.findById(existingOrder._id).select('deliveryCodeBlocked deliveryCodeLockedUntil deliveryCodeFails').lean();
            if (!current) return res.status(409).json({ error: 'ऑर्डर की स्थिति बदल गई; रिफ्रेश करें।' });
            if (current.deliveryCodeBlocked) return res.status(423).json({ code: 'CODE_BLOCKED', error: 'बहुत बार गलत PIN डाला गया। Super Admin से संपर्क करें।' });
            const lockUntil = current.deliveryCodeLockedUntil ? new Date(current.deliveryCodeLockedUntil).getTime() : 0;
            if (lockUntil > now || Number(current.deliveryCodeFails || 0) >= DELIVERY_CODE_MAX_FAILS) {
              return res.status(429).json({ code: 'CODE_LOCKED', error: 'गलत प्रयासों के कारण PIN अस्थायी रूप से लॉक है।', retryAfterSec: Math.max(1, Math.ceil(((lockUntil || (now + DELIVERY_CODE_LOCK_MS)) - now) / 1000)) });
            }
            return res.status(409).json({ error: 'ऑर्डर की स्थिति बदल गई; रिफ्रेश करें।' });
          }
          if (!safeCompareStrings(enteredCode, expectedCode)) {
            if (attempt.deliveryCodeFails >= DELIVERY_CODE_MAX_FAILS) {
              const hardBlock = attempt.deliveryCodeTotalFails >= DELIVERY_CODE_HARD_BLOCK_FAILS;
              await Order.updateOne(
                { _id: existingOrder._id, status: 'Out for Delivery', deliveryCodeFails: attempt.deliveryCodeFails },
                { $set: { deliveryCodeFails: 0, deliveryCodeBlocked: hardBlock, deliveryCodeLockedUntil: new Date(now + (hardBlock ? 100 * 365 * 24 * 60 * 60 * 1000 : DELIVERY_CODE_LOCK_MS)) } }
              );
              return res.status(hardBlock ? 423 : 429).json({ code: hardBlock ? 'CODE_BLOCKED' : 'CODE_LOCKED', error: hardBlock ? 'बहुत बार गलत PIN डाला गया। Super Admin से संपर्क करें।' : '4 गलत प्रयास हुए; PIN 15 मिनट के लिए लॉक है।', retryAfterSec: hardBlock ? undefined : Math.ceil(DELIVERY_CODE_LOCK_MS / 1000) });
            }
            return res.status(400).json({ code: 'CODE_WRONG', error: 'ग्राहक का डिलीवरी PIN सही नहीं है।', attemptsLeft: Math.max(0, DELIVERY_CODE_MAX_FAILS - attempt.deliveryCodeFails) });
          }
          await Order.updateOne(
            { _id: existingOrder._id, status: 'Out for Delivery', deliveryCodeFails: attempt.deliveryCodeFails },
            { $set: { deliveryCodeFails: 0 } }
          );
        }
      }
      updateDoc.status = status;
      if (status === 'Ready for Pickup' && existingOrder.status !== 'Ready for Pickup') updateDoc.readyForPickupAt = new Date();
      if (status === 'Delivered' && existingOrder.status !== 'Delivered') {
        updateDoc.deliveredVia = 'Shop';
        updateDoc.deliveredAtReal = new Date();
        updateDoc.deliveryCodeFails = 0;
      }
      if (status === 'Delivered' && !paymentCollectedMode && existingOrder.paymentCollectedMode === 'Pending') {
        updateDoc.paymentCollectedMode = 'Cash';
      } else if (status === 'Cancelled') {
        updateDoc.paymentCollectedMode = 'Pending';
        updateDoc.cancelledBy = 'Admin';
        updateDoc.cancelledAt = new Date();
      } else if (existingOrder.status === 'Cancelled' && status !== 'Cancelled') {
        updateDoc.cancelledBy = '';
        updateDoc.cancelledAt = null;
      }
      if (status === 'Delivered' || status === 'Cancelled') {
        updateDoc.statusSchedule = {
          cookingAt: null,
          outForDeliveryAt: null,
          deliveredAt: null,
          etaEndsAt: null,
          noteHi: '',
          noteEn: '',
          updatedAt: null,
        };
      }
    }

    if (adminNote !== undefined) updateDoc.adminNote = String(adminNote).trim().slice(0, 250);
    if (paymentCollectedMode !== undefined) {
      if (!['Pending', 'Cash', 'UPI'].includes(paymentCollectedMode)) {
        return res.status(400).json({ error: 'Invalid payment collection mode.' });
      }
      updateDoc.paymentCollectedMode = paymentCollectedMode;
    }

    if (riderId !== undefined) {
      if (!riderId) {
        updateDoc.assignedRider = { riderId: null, name: '', phone: '' };
      } else {
        if (!mongoose.Types.ObjectId.isValid(riderId)) {
          return res.status(400).json({ error: 'Invalid rider ID.' });
        }
        const shopVillageId = req.scopedShop && req.scopedShop.villageId ? (req.scopedShop.villageId._id || req.scopedShop.villageId) : null;
        const rider = await Rider.findOne({
          _id: riderId,
          isActive: { $ne: false },
          $or: [
            { shopId: req.scopedShopId },
            ...(shopVillageId ? [{ isPoolRider: true, villageId: shopVillageId }] : []),
          ],
        }).lean();
        if (!rider) return res.status(404).json({ error: 'Rider not found.' });
        if (!isSuperAdmin && String(existingOrder.assignedRider?.riderId || '') !== String(rider._id) && rider.isPoolRider && !isRiderEffectivelyOnline(rider)) {
          return res.status(400).json({ error: 'यह ज़ोन पूल राइडर अभी ऑफ़लाइन है। कृपया किसी ऑनलाइन राइडर को चुनें।' });
        }
        updateDoc.assignedRider = { riderId: rider._id, name: rider.name, phone: rider.phone };
      }
    }

    const isCancelling = status === 'Cancelled' && existingOrder.status !== 'Cancelled';
    const isUncancelling = status !== undefined && status !== 'Cancelled' && existingOrder.status === 'Cancelled';

    if (isCancelling) {
      updateDoc.stockRestored = true;
    } else if (isUncancelling) {
      updateDoc.stockRestored = false;
    }

    const queryFilter = !isSuperAdmin
      ? { _id: req.params.id, shopId: req.scopedShopId, status: existingOrder.status }
      : isCancelling
      ? { _id: req.params.id, shopId: req.scopedShopId, status: { $ne: 'Cancelled' } }
      : isUncancelling
      ? { _id: req.params.id, shopId: req.scopedShopId, status: 'Cancelled' }
      : { _id: req.params.id, shopId: req.scopedShopId, status: existingOrder.status };

    let updated = await Order.findOneAndUpdate(queryFilter, updateDoc, { returnDocument: 'after' }).lean();
    if (!updated) {
      if (status === 'Cancelled' && existingOrder.status === 'Cancelled') {
        updated = await Order.findOneAndUpdate(
          { _id: req.params.id, shopId: req.scopedShopId },
          updateDoc,
          { returnDocument: 'after' }
        ).lean();
      } else {
        return res.status(409).json({ error: 'Order status was changed concurrently. Please refresh.' });
      }
    }

    if (isCancelling && !existingOrder.stockRestored) {
      await restoreMenuStockSafely(existingOrder.items);
      if (existingOrder.couponCode) {
        await Coupon.updateOne(
          { shopId: req.scopedShopId, code: existingOrder.couponCode, usedCount: { $gt: 0 } },
          { $inc: { usedCount: -1 } }
        );
        invalidatePublicReadCache(req.scopedShopId);
      }
    }

    if (isUncancelling) {
      const reDecrements = (existingOrder.items || [])
        .filter((it) => it.menuItemId && it.quantity > 0)
        .map((it) => ({ id: it.menuItemId, vid: it.variantId || '', qty: it.quantity }));
      if (reDecrements.length > 0) {
        await commitStockDecrements(reDecrements, false).catch(() => {});
      }
      if (existingOrder.couponCode) {
        await Coupon.updateOne(
          {
            shopId: req.scopedShopId,
            code: existingOrder.couponCode,
            $or: [{ usageLimit: 0 }, { $expr: { $lt: ['$usedCount', '$usageLimit'] } }],
          },
          { $inc: { usedCount: 1 } }
        );
      }
      invalidatePublicReadCache(req.scopedShopId);
    }

    // Atomic Prepaid Platform Fee Settlement:
    // - Deduct on Delivered (all orders) OR on Accepted / Cooking / Out for Delivery (Website orders)
    // - Auto-refund ONLY when explicitly authorized by SUPER_ADMIN
    let feeSettlement = null;
    if (status !== undefined && ['Accepted', 'Delivered', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery'].includes(status)) {
      feeSettlement = await settleOrderPlatformFee(updated._id, status);
    } else if (status !== undefined && !['Accepted', 'Delivered', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery'].includes(status)) {
      feeSettlement = await settleOrderPlatformFee(updated._id, status, { allowRefund: isSuperAdmin });
    }
    if (feeSettlement && feeSettlement.action === 'DEDUCTED') updated.platformFeeDeducted = true;
    if (feeSettlement && feeSettlement.action === 'REFUNDED') updated.platformFeeDeducted = false;

    if (status === 'Delivered' && existingOrder.status !== 'Delivered' && updated.shopId) {
      await Shop.updateOne({ _id: updated.shopId }, { $inc: { totalOrdersDelivered: 1 } }).catch(() => {});
      invalidatePublicReadCache(updated.shopId);
    } else if (status !== undefined && status !== 'Delivered' && existingOrder.status === 'Delivered' && updated.shopId) {
      await Shop.updateOne({ _id: updated.shopId, totalOrdersDelivered: { $gt: 0 } }, { $inc: { totalOrdersDelivered: -1 } }).catch(() => {});
      invalidatePublicReadCache(updated.shopId);
    }

    // Rider alerting is assignment-triggered ONLY. Accept/ status changes alone must never ring riders.
    const prevRiderId = existingOrder.assignedRider && existingOrder.assignedRider.riderId ? String(existingOrder.assignedRider.riderId) : '';
    const nextRiderId = updated.assignedRider && updated.assignedRider.riderId ? String(updated.assignedRider.riderId) : '';
    if (riderId !== undefined && nextRiderId && nextRiderId !== prevRiderId) {
      const selectedRider = await Rider.findById(updated.assignedRider.riderId).select('_id name isPoolRider villageId').lean();
      if (selectedRider && selectedRider.isPoolRider) {
        const zoneId = selectedRider.villageId || updated.villageId || null;
        const poolQuery = {
          isPoolRider: true,
          isActive: { $ne: false },
          isOnline: true,
          ...(zoneId ? { $or: [{ villageId: zoneId }, { villageId: null }] } : { villageId: null }),
        };
        const poolRiders = await Rider.find(poolQuery).select('_id').lean().catch(() => []);
        const poolIds = poolRiders.map((r) => r._id);
        if (poolIds.length) {
          const delivEarn = Number(updated.deliveryCharge ?? 0);
          dispatchWebPushFilter(
            { role: 'RIDER', riderId: { $in: poolIds } },
            {
              type: 'RIDER_ORDER', orderNumber: updated.orderNumber, amount: updated.totalAmount,
              voiceTextHi: `साझा राइडर ध्यान दें! ${updated.shopNameHi || 'दुकान'} पर नया पिकअप है। डिलीवरी कमाई ${delivEarn} रुपये!`,
              title: `🛵 नया ज़ोन-पूल पिकअप (${updated.shopNameHi || 'दुकान'}) • कमाई ₹${delivEarn}`,
              body: `ऑर्डर ₹${updated.totalAmount} • सबसे पहले स्वीकार (Claim) करें!`,
              url: '/?openRider=1', tag: `pool-order-${updated.orderNumber}`,
              requireInteraction: true, vibrate: [600, 150, 600, 150, 800],
            }, { urgency: 'high', ttl: 3600 }
          ).catch(() => {});
        }
      } else {
        dispatchWebPushFilter(
          { role: 'RIDER', riderId: updated.assignedRider.riderId },
          {
            type: 'RIDER_ORDER', orderNumber: updated.orderNumber, amount: updated.totalAmount,
            voiceTextHi: `राइडर भाई ध्यान दें! ${updated.shopNameHi || 'दुकान'} से ${updated.totalAmount} रुपये का ऑर्डर पिकअप करें!`,
            title: `🛵 ₹${updated.totalAmount} का नया ऑर्डर! (${updated.shopNameHi || 'दुकान'})`,
            body: `ग्राहक: ${updated.customerName} • पता: ${updated.address}`,
            url: '/?openRider=1', tag: `rider-order-${updated.orderNumber}`,
            requireInteraction: true, vibrate: [600, 150, 600, 150, 800, 180, 1000],
          }, { urgency: 'high', ttl: 43200 }
        ).catch(() => {});
      }
    }

    // Notify Customer via Lock-Screen Web Push on status updates (Category-Aware: Cooking for Food, Packing for Retail!)
    if (status !== undefined && status !== existingOrder.status && updated.phone) {
      const brandCfg = await getBrandConfig();
      const sType = normalizeShopType(req.scopedShop && req.scopedShop.shopType);
      const isFoodShop = sType === 'FOOD_BAKERY';
      const sLabel = updated.shopNameHi || brandCfg.brandNameHi;
      const statusMsgMap = {
        Accepted: {
          title: `✅ आपका ऑर्डर ${updated.orderNumber} स्वीकार हो गया है!`,
          body: `${sLabel} ने आपका ऑर्डर स्वीकार कर लिया है और इसे तुरंत तैयार किया जा रहा है।`,
        },
        Cooking: {
          title: isFoodShop
            ? `🍳 आपका ऑर्डर ${updated.orderNumber} बन रहा है!`
            : `📦 आपका ऑर्डर ${updated.orderNumber} पैक हो रहा है!`,
          body: isFoodShop
            ? `${sLabel} में आपका ताज़ा ऑर्डर तैयार हो रहा है।`
            : `${sLabel} में आपका सामान सावधानी से पैक किया जा रहा है।`,
        },
        Packing: {
          title: `📦 आपका ऑर्डर ${updated.orderNumber} पैक हो रहा है!`,
          body: `${sLabel} में आपका सामान सावधानी से पैक किया जा रहा है।`,
        },
        'Ready for Pickup': {
          title: `🛍️ आपका ऑर्डर पिकअप के लिए तैयार है! (${updated.orderNumber})`,
          body: `${sLabel} से आपका ऑर्डर पिकअप के लिए तैयार है और अब डिलीवरी के लिए आगे बढ़ेगा।`,
        },
        'Out for Delivery': {
          title: `🛵 आपका ऑर्डर रास्ते में है! (${updated.orderNumber})`,
          body: `डिलीवरी पार्टनर निकल चुका है। कृपया डिलीवरी पर अपना 4-अंकों का कोड तैयार रखें।`,
        },
        Delivered: {
          title: `✅ ऑर्डर ${updated.orderNumber} सफलतापूर्वक डिलीवर हो गया!`,
          body: `${brandCfg.brandNameHi} (${sLabel}) से खरीदारी के लिए धन्यवाद! 🙏`,
        },
        Cancelled: {
          title: `❌ ऑर्डर ${updated.orderNumber} रद्द किया गया`,
          body: `आपका ऑर्डर रद्द हो गया है। सहायता के लिए दुकान से संपर्क करें।`,
        },
      };
      const sm = statusMsgMap[status];
      if (sm) {
        dispatchWebPushFilter(
          { role: 'CUSTOMER', phone: updated.phone },
          {
            type: 'ORDER_STATUS',
            title: sm.title,
            body: sm.body,
            url: '/?trackOrder=1',
            tag: `ord-status-${updated.orderNumber}`,
            vibrate: [250, 120, 250],
          },
          { urgency: 'high', ttl: 7200 }
        ).catch(() => {});
      }
    }

    res.json({ order: maskOrderForAdmin(updated, isSuperAdmin), feeSettlement });
  } catch (err) {
    console.error('PATCH /api/admin/orders/:id/status error:', err);
    res.status(500).json({ error: 'Failed to update order.' });
  }
});

app.patch('/api/admin/orders/:id/schedule', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const existingOrder = await Order.findOne({ _id: req.params.id, shopId: req.scopedShopId }).lean();
    if (!existingOrder) {
      return res.status(404).json({ error: 'Order not found.' });
    }
    if (existingOrder.status === 'Delivered' || existingOrder.status === 'Cancelled') {
      return res.status(400).json({ error: 'Cannot schedule a Delivered or Cancelled order.' });
    }

    const {
      cookingInMin,
      outForDeliveryInMin,
      deliveredInMin,
      etaInMin,
      noteHi,
      noteEn,
      clearSchedule,
    } = req.body || {};

    const nowMs = Date.now();
    if (clearSchedule === true) {
      const cleared = await Order.findOneAndUpdate(
        { _id: req.params.id, shopId: req.scopedShopId },
        {
          $set: {
            statusSchedule: {
              cookingAt: null,
              outForDeliveryAt: null,
              deliveredAt: null,
              etaEndsAt: null,
              noteHi: '',
              noteEn: '',
              updatedAt: null,
            },
          },
        },
        { returnDocument: 'after' }
      ).lean();
      if (!cleared) return res.status(404).json({ error: 'Order not found.' });
      return res.json({ order: maskOrderForAdmin(cleared, req.admin?.role === 'SUPER_ADMIN'), serverNow: new Date(nowMs).toISOString() });
    }

    const parseMin = (val) => {
      if (val === undefined || val === null || val === '') return null;
      const n = Number(val);
      if (!Number.isFinite(n) || n < 0 || n > 1440) return null;
      return n;
    };

    const cMin = parseMin(cookingInMin);
    const oMin = parseMin(outForDeliveryInMin);
    const dMin = parseMin(deliveredInMin);
    const eMin = parseMin(etaInMin);

    if (cMin !== null && oMin !== null && cMin > oMin) {
      return res.status(400).json({ error: 'Cooking time cannot be later than Out for Delivery time.' });
    }
    if (oMin !== null && dMin !== null && oMin > dMin) {
      return res.status(400).json({ error: 'Out for Delivery time cannot be later than Delivered time.' });
    }
    // Out-for-delivery ETA is informational; the vendor may also explicitly self-dispatch.
    // A scheduled delivery time is only an ETA; actual Delivered status still requires a verified PIN.
    if (cMin !== null && dMin !== null && cMin > dMin) {
      return res.status(400).json({ error: 'Cooking time cannot be later than Delivered time.' });
    }

    let nextStatus = existingOrder.status;
    let nextPaymentMode = existingOrder.paymentCollectedMode;
    if (cMin === 0 && existingOrder.status === 'Accepted') {
      nextStatus = normalizeShopType(req.scopedShop?.shopType) === 'FOOD_BAKERY' ? 'Cooking' : 'Packing';
    }

    const cookingAt = cMin !== null && cMin > 0 ? new Date(nowMs + cMin * 60000) : null;
    const outForDeliveryAt = oMin !== null && oMin > 0 ? new Date(nowMs + oMin * 60000) : null;
    const deliveredAt = dMin !== null && dMin > 0 ? new Date(nowMs + dMin * 60000) : null;

    let etaEndsAt = null;
    if (eMin !== null && eMin > 0) {
      etaEndsAt = new Date(nowMs + eMin * 60000);
    } else if (deliveredAt) {
      etaEndsAt = deliveredAt;
    } else if (outForDeliveryAt) {
      etaEndsAt = outForDeliveryAt;
    } else if (cookingAt) {
      etaEndsAt = cookingAt;
    }

    const scheduleObj =
      nextStatus === 'Delivered'
        ? {
            cookingAt: null,
            outForDeliveryAt: null,
            deliveredAt: null,
            etaEndsAt: null,
            noteHi: '',
            noteEn: '',
            updatedAt: null,
          }
        : {
            cookingAt,
            outForDeliveryAt,
            deliveredAt,
            etaEndsAt,
            noteHi: noteHi ? String(noteHi).trim().slice(0, 140) : '',
            noteEn: noteEn ? String(noteEn).trim().slice(0, 140) : '',
            updatedAt: new Date(nowMs),
          };

    const updated = await Order.findOneAndUpdate(
      { _id: req.params.id, shopId: req.scopedShopId, status: { $nin: ['Delivered', 'Cancelled'] } },
      {
        $set: {
          status: nextStatus,
          paymentCollectedMode: nextPaymentMode,
          statusSchedule: scheduleObj,
          ...(nextStatus === 'Delivered' ? { deliveredVia: 'Shop', deliveredAtReal: new Date() } : {}),
        },
      },
      { returnDocument: 'after' }
    ).lean();
    if (!updated) {
      return res.status(409).json({ error: 'Order was already delivered or cancelled. Please refresh.' });
    }
    if (['Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery', 'Delivered'].includes(nextStatus)) {
      const schFee = await settleOrderPlatformFee(updated._id, nextStatus).catch(() => null);
      if (schFee && schFee.action === 'DEDUCTED') updated.platformFeeDeducted = true;
    }
    if (nextStatus === 'Delivered' && existingOrder.status !== 'Delivered' && updated.shopId) {
      await Shop.updateOne({ _id: updated.shopId }, { $inc: { totalOrdersDelivered: 1 } }).catch(() => {});
    }

    res.json({ order: maskOrderForAdmin(updated, req.admin?.role === 'SUPER_ADMIN'), serverNow: new Date(nowMs).toISOString() });
  } catch (err) {
    console.error('PATCH /api/admin/orders/:id/schedule error:', err);
    res.status(500).json({ error: 'Failed to save order schedule.' });
  }
});

app.delete('/api/admin/orders/:id', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const existing = await Order.findOne({ _id: req.params.id, shopId: req.scopedShopId }).lean();
    if (!existing) return res.status(404).json({ error: 'Order not found.' });
    if (req.admin.role !== 'SUPER_ADMIN') {
      if (existing.status === 'Delivered' || existing.platformFeeDeducted) {
        return res.status(403).json({
          code: 'DELIVERED_ORDER_DELETE_LOCKED',
          error: 'डिलीवर्ड/स्वीकृत ऑर्डर को दुकानदार डिलीट नहीं कर सकते। सहायता के लिए सुपर एडमिन से संपर्क करें। (Settled or delivered orders cannot be deleted by shopkeepers.)',
        });
      }
      if (existing.source === 'Website') {
        return res.status(403).json({
          code: 'ACTIVE_WEBSITE_ORDER_DELETE_LOCKED',
          error: 'ऑनलाइन (Website) ऑर्डर को दुकानदार डिलीट नहीं कर सकते — हर ऑनलाइन ऑर्डर का रिकॉर्ड सुरक्षित रहता है।',
        });
      }
    }
    const deleted = await Order.findOneAndDelete({ _id: req.params.id, shopId: req.scopedShopId }).lean();
    if (!deleted) return res.status(404).json({ error: 'Order not found.' });
    if (deleted.status !== 'Cancelled' && deleted.status !== 'Delivered' && !deleted.stockRestored) {
      await restoreMenuStockSafely(deleted.items);
      if (deleted.couponCode) {
        await Coupon.updateOne(
          { shopId: req.scopedShopId, code: deleted.couponCode, usedCount: { $gt: 0 } },
          { $inc: { usedCount: -1 } }
        );
        invalidatePublicReadCache(req.scopedShopId);
      }
    }
    res.json({ deletedId: req.params.id });
  } catch (err) {
    console.error('DELETE /api/admin/orders/:id error:', err);
    res.status(500).json({ error: 'Failed to delete order.' });
  }
});

// --- DELIVERY RIDERS & COD CASH RECONCILIATION ---

app.get('/api/admin/riders', requireAdmin, async (req, res) => {
  try {
    const IST_OFFSET_MS = 5.5 * 60 * 60 * 1000;
    const nowIst = new Date(Date.now() + IST_OFFSET_MS);
    const startOfTodayIstInUtc = new Date(
      Date.UTC(nowIst.getUTCFullYear(), nowIst.getUTCMonth(), nowIst.getUTCDate()) - IST_OFFSET_MS
    );

    const shopVillageId = req.scopedShop && req.scopedShop.villageId ? req.scopedShop.villageId._id || req.scopedShop.villageId : null;
    // Return the shop's own riders plus active village pool riders so the
    // order-assignment selector and shared-pool dispatch flow remain available.
    const riderFilter = shopVillageId
      ? {
          $or: [
            { shopId: req.scopedShopId },
            { isPoolRider: true, villageId: shopVillageId, isActive: { $ne: false } },
          ],
        }
      : { shopId: req.scopedShopId };

    const [riders, riderStatsAgg] = await Promise.all([
      Rider.find(riderFilter).sort({ isPoolRider: 1, createdAt: -1 }).lean(),
      Order.aggregate([
        { $match: { shopId: req.scopedShopId, 'assignedRider.riderId': { $ne: null } } },
        {
          $group: {
            _id: '$assignedRider.riderId',
            todayCount: { $sum: { $cond: [{ $gte: ['$createdAt', startOfTodayIstInUtc] }, 1, 0] } },
            deliveredCount: { $sum: { $cond: [{ $eq: ['$status', 'Delivered'] }, 1, 0] } },
            activeCount: { $sum: { $cond: [{ $in: ['$status', ['Pending', 'Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery']] }, 1, 0] } },
            cashCollected: {
              $sum: { $cond: [{ $and: [{ $eq: ['$status', 'Delivered'] }, { $eq: ['$paymentCollectedMode', 'Cash'] }] }, '$totalAmount', 0] },
            },
            upiCollected: {
              $sum: { $cond: [{ $and: [{ $eq: ['$status', 'Delivered'] }, { $eq: ['$paymentCollectedMode', 'UPI'] }] }, '$totalAmount', 0] },
            },
            pendingCollection: {
              $sum: { $cond: [{ $and: [{ $eq: ['$status', 'Delivered'] }, { $eq: ['$paymentCollectedMode', 'Pending'] }] }, '$totalAmount', 0] },
            },
            unsettledCash: {
              $sum: {
                $cond: [
                  { $and: [{ $eq: ['$status', 'Delivered'] }, { $eq: ['$paymentCollectedMode', 'Cash'] }, { $ne: ['$riderCashSettled', true] }] },
                  '$totalAmount',
                  0,
                ],
              },
            },
          },
        },
      ]),
    ]);

    const visibleRiders = riders.filter((r) => !r.isPoolRider || isRiderEffectivelyOnline(r));
    const riderStatsMap = new Map(riderStatsAgg.map((st) => [String(st._id), st]));
    const enriched = visibleRiders.map((r) => {
      const st = riderStatsMap.get(String(r._id)) || {};
      return {
        ...r,
        isPoolRider: Boolean(r.isPoolRider),
        isOnline: isRiderEffectivelyOnline(r),
        todayCount: st.todayCount || 0,
        deliveredCount: st.deliveredCount || 0,
        activeCount: st.activeCount || 0,
        cashCollected: st.cashCollected || 0,
        upiCollected: st.upiCollected || 0,
        pendingCollection: st.pendingCollection || 0,
        unsettledCash: st.unsettledCash || 0,
      };
    });

    res.json({ riders: enriched });
  } catch (err) {
    console.error('GET /api/admin/riders error:', err);
    res.status(500).json({ error: 'Failed to load riders.' });
  }
});

app.post('/api/admin/riders', requireAdmin, async (req, res) => {
  try {
    const { name, phone, vehicleNote, username, password } = req.body || {};
    const cleanName = typeof name === 'string' ? name.trim() : '';
    const cleanPhone = normalizeIndianPhone(phone);
    if (cleanName.length < 2 || !cleanPhone) {
      return res.status(400).json({ error: 'Valid rider name and 10-digit Indian phone are required.' });
    }
    const riderDoc = {
      shopId: req.scopedShopId,
      name: cleanName.slice(0, 80),
      phone: cleanPhone,
      vehicleNote: vehicleNote ? String(vehicleNote).trim().slice(0, 60) : 'Bike',
    };
    const wantsLogin = (typeof username === 'string' && username.trim() !== '') || (typeof password === 'string' && password !== '');
    if (wantsLogin) {
      const displayUser = cleanRiderUsernameDisplay(username);
      const cleanUser = normalizeRiderUsername(username);
      if (!cleanUser || !displayUser) {
        return res.status(400).json({ error: 'Username 4-20 characters: letters, digits, dot or underscore; capitalization is preserved for display.' });
      }
      if (!validateRiderPassword(password)) {
        return res.status(400).json({ error: 'Password must be at least 6 characters.' });
      }
      if (await Rider.exists({ username: cleanUser })) {
        return res.status(400).json({ error: 'This username is already taken. Please choose another.' });
      }
      riderDoc.username = cleanUser;
      riderDoc.usernameDisplay = displayUser;
      riderDoc.passwordHash = hashVendorPassword(password);
    }
    const created = await Rider.create(riderDoc);
    const rider = created.toObject();
    delete rider.passwordHash;
    res.status(201).json({ rider });
  } catch (err) {
    if (err.code === 11000) {
      const dupKey = err.keyPattern || {};
      return res.status(400).json({
        error: dupKey.username ? 'This username is already taken. Please choose another.' : 'Rider with this phone already exists.',
      });
    }
    console.error('POST /api/admin/riders error:', err);
    res.status(500).json({ error: 'Failed to add rider.' });
  }
});

app.post('/api/admin/riders/:id/settle', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const shopVillageId = req.scopedShop && req.scopedShop.villageId ? req.scopedShop.villageId._id || req.scopedShop.villageId : null;
    const riderExists = await Rider.exists({
      _id: req.params.id,
      $or: [{ shopId: req.scopedShopId }, ...(shopVillageId ? [{ isPoolRider: true, villageId: shopVillageId }] : [])],
    });
    if (!riderExists) return res.status(404).json({ error: 'Rider not found.' });

    const result = await Order.updateMany(
      {
        shopId: req.scopedShopId,
        'assignedRider.riderId': req.params.id,
        status: 'Delivered',
        paymentCollectedMode: 'Cash',
        riderCashSettled: { $ne: true },
      },
      { $set: { riderCashSettled: true } }
    );
    res.json({ settledCount: result.modifiedCount || 0 });
  } catch (err) {
    console.error('POST /api/admin/riders/:id/settle error:', err);
    res.status(500).json({ error: 'Failed to settle rider cash.' });
  }
});

app.delete('/api/admin/riders/:id', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const deleted = await Rider.findOneAndDelete({ _id: req.params.id, shopId: req.scopedShopId }).lean();
    if (!deleted) return res.status(404).json({ error: 'Rider not found.' });
    res.json({ deletedId: req.params.id });
  } catch (err) {
    console.error('DELETE /api/admin/riders/:id error:', err);
    res.status(500).json({ error: 'Failed to delete rider.' });
  }
});

// --- RIDER ACCOUNTS (managed by the shopkeeper) ---

app.post('/api/admin/riders/:id/credentials', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const { username, password } = req.body || {};
    const rider = await Rider.findOne({ _id: req.params.id, shopId: req.scopedShopId }).lean();
    if (!rider) return res.status(404).json({ error: 'Rider not found.' });
    const setDoc = {};
    const hasUsernameInput = username !== undefined && username !== '';
    const displayUser = hasUsernameInput ? cleanRiderUsernameDisplay(username) : (rider.usernameDisplay || rider.username || '');
    const cleanUser = hasUsernameInput ? normalizeRiderUsername(username) : rider.username || '';
    if (!cleanUser || (hasUsernameInput && !displayUser)) {
      return res.status(400).json({ error: 'Username 4-20 characters: letters, digits, dot or underscore; capitalization is preserved for display.' });
    }
    if (cleanUser !== rider.username) {
      if (await Rider.exists({ username: cleanUser, _id: { $ne: rider._id } })) {
        return res.status(400).json({ error: 'This username is already taken. Please choose another.' });
      }
      setDoc.username = cleanUser;
    }
    if (hasUsernameInput && displayUser !== (rider.usernameDisplay || '')) {
      setDoc.usernameDisplay = displayUser;
    }
    if (password !== undefined && password !== '') {
      if (!validateRiderPassword(password)) {
        return res.status(400).json({ error: 'Password must be at least 6 characters.' });
      }
      setDoc.passwordHash = hashVendorPassword(password);
    } else if (!rider.username) {
      return res.status(400).json({ error: 'Password is required when creating a rider login.' });
    }
    if (Object.keys(setDoc).length === 0) return res.json({ username: cleanUser, usernameDisplay: displayUser || rider.usernameDisplay || rider.username || '', changed: false });
    await Rider.updateOne({ _id: rider._id, shopId: req.scopedShopId }, { $set: setDoc });
    res.json({ username: cleanUser, usernameDisplay: displayUser || rider.usernameDisplay || rider.username || '', changed: true });
  } catch (err) {
    if (err && err.code === 11000) return res.status(400).json({ error: 'This username is already taken. Please choose another.' });
    console.error('POST /api/admin/riders/:id/credentials error:', err);
    res.status(500).json({ error: 'Failed to save rider login.' });
  }
});

app.patch('/api/admin/riders/:id/active', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const isActive = req.body && req.body.isActive === false ? false : true;
    const rider = await Rider.findOneAndUpdate(
      { _id: req.params.id, shopId: req.scopedShopId },
      { $set: isActive ? { isActive } : { isActive, isOnline: false, onlineChangedAt: new Date() } },
      { returnDocument: 'after' }
    ).lean();
    if (!rider) return res.status(404).json({ error: 'Rider not found.' });
    res.json({ rider });
  } catch (err) {
    console.error('PATCH /api/admin/riders/:id/active error:', err);
    res.status(500).json({ error: 'Failed to update rider.' });
  }
});

// --- RIDER APP API ---

const riderApiLimiter = createRateLimiter({
  max: 240,
  windowMs: 5 * 60 * 1000,
  errorMessage: 'Too many requests. Please wait a moment.',
});
const riderDeliverLimiter = createRateLimiter({
  max: 40,
  windowMs: 10 * 60 * 1000,
  errorMessage: 'Too many delivery attempts. Please wait a few minutes.',
});
const DUMMY_RIDER_HASH = hashVendorPassword(crypto.randomBytes(8).toString('hex'));

app.post('/api/rider/login', staffLoginRateLimiter, async (req, res) => {
  try {
    const ip = req.ip || 'unknown';
    const username = normalizeRiderUsername(req.body && req.body.username);
    const password = req.body && typeof req.body.password === 'string' ? req.body.password : '';
    const ipKey = `rider-ip:${ip}`;
    const userKey = `rider-user:${username || 'none'}`;
    for (const key of [ipKey, userKey]) {
      const check = checkLoginRateLimit(key);
      if (!check.allowed) {
        return res.status(429).json({ error: `Too many failed attempts. Try again in ${check.retryAfterSec} seconds.` });
      }
    }
    if (!username || !password) {
      return res.status(400).json({ error: 'Username and password are required.' });
    }
    const rider = await Rider.findOne({ username }).select('+passwordHash').lean();
    const passwordOk = verifyVendorPassword(password, rider && rider.passwordHash ? rider.passwordHash : DUMMY_RIDER_HASH);
    if (!rider || !rider.passwordHash || !passwordOk) {
      recordFailedLogin(ipKey);
      recordFailedLogin(userKey);
      return res.status(401).json({ error: 'Invalid username or password.' });
    }
    if (rider.isActive === false) {
      return res.status(403).json({ error: 'Your rider account is turned off by the shop.' });
    }
    const isPool = Boolean(rider.isPoolRider);
    let shopInfo = null;
    if (isPool) {
      const [vil, brand] = await Promise.all([
        rider.villageId ? Village.findById(rider.villageId).select('nameHi nameEn isActive').lean() : null,
        getBrandConfig(),
      ]);
      if (vil && vil.isActive === false) {
        return res.status(403).json({ error: 'This village zone is currently inactive.' });
      }
      shopInfo = {
        nameHi: `${brand.brandNameHi} ज़ोन पूल${vil ? ' • ' + vil.nameHi : ''}`,
        nameEn: `${brand.brandNameEn} Zone Pool${vil ? ' • ' + vil.nameEn : ''}`,
        isPool: true,
      };
    } else {
      const shop = await Shop.findById(rider.shopId).select('nameHi nameEn isApproved').lean();
      if (!shop || !shop.isApproved) {
        return res.status(403).json({ error: 'This shop is currently suspended.' });
      }
      shopInfo = { nameHi: shop.nameHi, nameEn: shop.nameEn, isPool: false };
    }
    clearFailedLogins(ipKey);
    clearFailedLogins(userKey);
    await Rider.updateOne({ _id: rider._id }, { $set: { lastLoginAt: new Date() } }).catch(() => {});
    res.json({
      token: createRiderToken(rider),
      expiresInSeconds: Math.floor(RIDER_SESSION_MS / 1000),
      rider: {
        _id: String(rider._id),
        name: rider.name,
        phone: rider.phone,
        username: rider.username,
        isPoolRider: isPool,
      },
      shop: shopInfo,
    });
  } catch (err) {
    console.error('POST /api/rider/login error:', err);
    res.status(500).json({ error: 'Failed to log in.' });
  }
});

function maskedRiderOrder(o, shopMeta = null) {
  return {
    _id: String(o._id),
    orderNumber: o.orderNumber,
    status: o.status,
    masked: true,
    shopId: o.shopId ? String(o.shopId) : '',
    shopNameHi: shopMeta ? shopMeta.nameHi : (o.shopNameHi || ''),
    shopNameEn: shopMeta ? shopMeta.nameEn : (o.shopNameEn || ''),
    villageNameHi: shopMeta?.villageId?.nameHi || o.villageNameHi || o.deliveryAreaSnapshot?.nameHi || '',
    villageNameEn: shopMeta?.villageId?.nameEn || o.villageNameEn || o.deliveryAreaSnapshot?.nameEn || '',
    customerName: '*****',
    phone: '*****',
    address: '*****',
    customerNote: '',
    items: [],
    gpsLocation: null,
    subtotal: o.subtotal,
    discountAmount: o.discountAmount,
    deliveryCharge: o.deliveryCharge,
    distanceKm: o.distanceKm ?? null, fuelSurcharge: o.fuelSurcharge || 0, surgeAmount: o.surgeAmount || 0, riderPayout: o.riderPayout ?? null,
    riderTip: o.riderTip || 0,
    customerPlatformFee: o.customerPlatformFee,
    totalAmount: o.totalAmount,
    paymentCollectedMode: o.paymentCollectedMode,
    riderCashSettled: !!o.riderCashSettled,
    deliveredAt: o.deliveredAtReal || o.updatedAt || null,
  };
}

function activeRiderOrder(o, now, shopMeta = null, claimable = false) {
  const lockedMs = o.deliveryCodeLockedUntil ? new Date(o.deliveryCodeLockedUntil).getTime() - now : 0;
  const blocked = !!o.deliveryCodeBlocked;
  return {
    _id: String(o._id),
    orderNumber: o.orderNumber,
    status: o.status,
    masked: false,
    claimable: Boolean(claimable),
    shopId: o.shopId ? String(o.shopId) : '',
    shopNameHi: shopMeta ? shopMeta.nameHi : '',
    shopNameEn: shopMeta ? shopMeta.nameEn : '',
    shopSupportPhone: shopMeta ? shopMeta.supportPhone || '' : '',
    villageNameHi: shopMeta?.villageId?.nameHi || o.villageNameHi || o.deliveryAreaSnapshot?.nameHi || '',
    villageNameEn: shopMeta?.villageId?.nameEn || o.villageNameEn || o.deliveryAreaSnapshot?.nameEn || '',
    customerName: claimable ? `${String(o.customerName || '').slice(0, 14)}` : o.customerName,
    phone: claimable ? '' : o.phone,
    address: claimable ? (o.villageNameHi || o.villageNameEn || o.deliveryAreaSnapshot?.nameHi || o.deliveryAreaSnapshot?.nameEn || 'डिलीवरी क्षेत्र') : o.address,
    customerNote: o.customerNote || '',
    items: (o.items || []).map((it) => ({
      nameHi: it.nameHi,
      nameEn: it.nameEn,
      variantLabelHi: it.variantLabelHi || '',
      variantLabelEn: it.variantLabelEn || '',
      quantity: it.quantity,
    })),
    gpsLocation: claimable
      ? null
      : o.gpsLocation && Number.isFinite(o.gpsLocation.lat) && Number.isFinite(o.gpsLocation.lng)
        ? { lat: o.gpsLocation.lat, lng: o.gpsLocation.lng, mapLink: o.gpsLocation.mapLink || '' }
        : null,
    subtotal: o.subtotal,
    discountAmount: o.discountAmount,
    deliveryCharge: o.deliveryCharge,
    distanceKm: o.distanceKm ?? null, fuelSurcharge: o.fuelSurcharge || 0, surgeAmount: o.surgeAmount || 0, riderPayout: o.riderPayout ?? null,
    riderTip: o.riderTip || 0,
    customerPlatformFee: o.customerPlatformFee,
    totalAmount: o.totalAmount,
    paymentCollectedMode: o.paymentCollectedMode,
    codeRequired: !!o.deliveryCodeRequired,
    codeBlocked: blocked,
    codeLockedSeconds: !blocked && lockedMs > 0 ? Math.ceil(lockedMs / 1000) : 0,
    codeAttemptsLeft: Math.max(0, DELIVERY_CODE_MAX_FAILS - Number(o.deliveryCodeFails || 0)),
    unreachableDispute: o.unreachableDispute || { status: 'NONE' },
    createdAt: o.createdAt,
  };
}

app.get('/api/rider/orders', riderApiLimiter, requireRider, async (req, res) => {
  try {
    const now = Date.now();
    const isPool = Boolean(req.rider.isPoolRider);
    // Heartbeat: proves the rider app is open (used for the shopkeeper's Online badge).
    Rider.updateOne({ _id: req.rider._id }, { $set: { lastSeenAt: new Date(now) } }).catch(() => {});
    const since = new Date(now - 24 * 60 * 60 * 1000);

    const assignedMatch = isPool
      ? { 'assignedRider.riderId': req.rider._id }
      : { shopId: req.rider.shopId, 'assignedRider.riderId': req.rider._id };

    let zoneShops = [];
    if (isPool && req.rider.villageId) {
      zoneShops = await Shop.find({ villageId: req.rider.villageId, isApproved: true })
        .select('_id nameHi nameEn supportPhone villageId')
        .populate('villageId', 'nameHi nameEn')
        .lean();
    } else if (req.rider.shopId) {
      const riderShopMeta = await Shop.findById(req.rider.shopId)
        .select('_id nameHi nameEn supportPhone villageId')
        .populate('villageId', 'nameHi nameEn')
        .lean();
      zoneShops = riderShopMeta ? [riderShopMeta] : [];
    }
    const zoneShopIds = zoneShops.map((s) => s._id);

    const [orders, openPoolOrders, cashAgg] = await Promise.all([
      Order.find({
        ...assignedMatch,
        $or: [
          { status: { $in: ['Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery'] } },
          { status: 'Delivered', $or: [{ deliveredAtReal: { $gte: since } }, { deliveredAtReal: null, updatedAt: { $gte: since } }] },
        ],
      })
        .select(
          'shopId orderNumber status customerName phone address customerNote gpsLocation items subtotal discountAmount deliveryCharge distanceKm fuelSurcharge surgeAmount riderPayout riderTip customerPlatformFee totalAmount paymentCollectedMode riderCashSettled deliveryCodeRequired deliveryCodeFails deliveryCodeLockedUntil deliveryCodeBlocked unreachableDispute deliveredAtReal villageNameHi villageNameEn deliveryAreaSnapshot createdAt updatedAt'
        )
        .sort({ createdAt: -1 })
        .limit(60)
        .lean(),
      isPool && req.rider.isOnline === true && zoneShopIds.length > 0
        ? Order.find({
            shopId: { $in: zoneShopIds },
            status: { $in: ['Accepted', 'Cooking', 'Packing', 'Ready for Pickup'] },
            riderPoolBroadcastAt: { $ne: null },
            $or: [{ 'assignedRider.riderId': null }, { assignedRider: null }],
            createdAt: { $gte: since },
          })
            .select(
              'shopId orderNumber status customerName address customerNote gpsLocation items subtotal discountAmount deliveryCharge distanceKm fuelSurcharge surgeAmount riderPayout riderTip customerPlatformFee totalAmount paymentCollectedMode riderPoolBroadcastAt villageNameHi villageNameEn deliveryAreaSnapshot createdAt'
            )
            .sort({ createdAt: -1 })
            .limit(25)
            .lean()
        : Promise.resolve([]),
      Order.aggregate([
        {
          $match: {
            ...assignedMatch,
            status: 'Delivered',
            paymentCollectedMode: 'Cash',
            riderCashSettled: { $ne: true },
          },
        },
        {
          $group: {
            _id: '$shopId',
            total: { $sum: { $ifNull: ['$totalAmount', 0] } },
            shopItemAmount: { $sum: { $subtract: [{ $ifNull: ['$subtotal', 0] }, { $ifNull: ['$discountAmount', 0] }] } },
            deliveryPartnerFee: { $sum: { $ifNull: ['$deliveryCharge', 0] } },
            customerPlatformFee: { $sum: { $ifNull: ['$customerPlatformFee', 0] } },
            count: { $sum: 1 },
          },
        },
      ]),
    ]);

    const extraShopIds = [
      ...new Set(
        [...orders, ...openPoolOrders, ...cashAgg.map((c) => ({ shopId: c._id }))]
          .map((o) => (o.shopId ? String(o.shopId) : ''))
          .filter(Boolean)
      ),
    ];
    const shopMetaMap = new Map(zoneShops.map((s) => [String(s._id), s]));
    const missingShopIds = extraShopIds.filter((id) => !shopMetaMap.has(id));
    if (missingShopIds.length > 0) {
      const extraDocs = await Shop.find({ _id: { $in: missingShopIds } }).select('_id nameHi nameEn supportPhone').lean();
      for (const d of extraDocs) shopMetaMap.set(String(d._id), d);
    }

    const list = orders.map((o) => {
      const sm = shopMetaMap.get(String(o.shopId || '')) || null;
      return o.status === 'Delivered' ? maskedRiderOrder(o, sm) : activeRiderOrder(o, now, sm, false);
    });
    const poolClaimable = (openPoolOrders || []).map((o) => {
      const sm = shopMetaMap.get(String(o.shopId || '')) || null;
      return activeRiderOrder(o, now, sm, true);
    });

    const cashTotal = cashAgg.reduce((s, r) => s + (r.total || 0), 0);
    const cashCount = cashAgg.reduce((s, r) => s + (r.count || 0), 0);
    const cashByShop = cashAgg.map((r) => {
      const sm = shopMetaMap.get(String(r._id || '')) || {};
      return {
        shopId: String(r._id || ''),
        shopNameHi: sm.nameHi || 'दुकान',
        shopNameEn: sm.nameEn || 'Shop',
        amount: r.total || 0,
        customerCollectedTotal: r.total || 0,
        shopItemAmount: r.shopItemAmount || 0,
        deliveryPartnerFee: r.deliveryPartnerFee || 0,
        customerPlatformFee: r.customerPlatformFee || 0,
        count: r.count || 0,
      };
    });

    res.json({
      rider: {
        _id: String(req.rider._id),
        name: req.rider.name,
        phone: req.rider.phone,
        username: req.rider.username,
        usernameDisplay: req.rider.usernameDisplay || req.rider.username,
        isOnline: !!req.rider.isOnline,
        isPoolRider: isPool,
      },
      shop: { nameHi: req.riderShop.nameHi, nameEn: req.riderShop.nameEn, isPool },
      orders: list,
      poolOrders: poolClaimable,
      cashToHandOver: cashTotal,
      cashOrdersCount: cashCount,
      cashByShop,
      poolCashSummary: isPool ? cashAgg.reduce((summary, row) => ({
        count: summary.count + Number(row.count || 0),
        shopItemAmount: summary.shopItemAmount + Number(row.shopItemAmount || 0),
        customerCollectedTotal: summary.customerCollectedTotal + Number(row.total || 0),
        deliveryPartnerFee: summary.deliveryPartnerFee + Number(row.deliveryPartnerFee || 0),
        customerPlatformFee: summary.customerPlatformFee + Number(row.customerPlatformFee || 0),
      }), { count: 0, shopItemAmount: 0, customerCollectedTotal: 0, deliveryPartnerFee: 0, customerPlatformFee: 0 }) : null,
      serverNow: new Date(now).toISOString(),
    });
  } catch (err) {
    console.error('GET /api/rider/orders error:', err);
    res.status(500).json({ error: 'Failed to load orders.' });
  }
});

// Shared Pool Rider Order Claim Endpoint (Atomic first-tap wins — zero duplicate claim!)
app.post('/api/rider/orders/:id/claim', riderApiLimiter, requireRider, validateObjectId, async (req, res) => {
  try {
    if (!req.rider.isPoolRider || !req.rider.villageId) {
      return res.status(403).json({ error: 'केवल ज़ोन पूल राइडर ही ओपन ऑर्डर क्लेम कर सकते हैं।' });
    }
    const targetOrder = await Order.findById(req.params.id).select('shopId status assignedRider orderNumber').lean();
    if (!targetOrder) return res.status(404).json({ error: 'ऑर्डर नहीं मिला।' });

    const shopOk = await Shop.exists({ _id: targetOrder.shopId, villageId: req.rider.villageId, isApproved: true });
    if (!shopOk) {
      return res.status(403).json({ error: 'यह ऑर्डर आपके क्षेत्र का नहीं है।' });
    }

    const claimed = await Order.findOneAndUpdate(
      {
        _id: req.params.id,
        status: { $in: ['Accepted', 'Cooking', 'Packing', 'Ready for Pickup'] },
        riderPoolBroadcastAt: { $ne: null },
        $or: [{ 'assignedRider.riderId': null }, { assignedRider: null }],
      },
      {
        $set: {
          assignedRider: {
            riderId: req.rider._id,
            name: req.rider.name,
            phone: req.rider.phone,
            assignedAt: new Date(),
          },
        },
      },
      { returnDocument: 'after' }
    ).lean();

    if (!claimed) {
      return res.status(409).json({
        code: 'ALREADY_CLAIMED',
        error: 'यह ऑर्डर पहले ही किसी अन्य राइडर को मिल चुका है या स्थिति बदल गई है।',
      });
    }

    res.json({ ok: true, orderId: String(claimed._id), orderNumber: claimed.orderNumber });
  } catch (err) {
    console.error('POST /api/rider/orders/:id/claim error:', err);
    res.status(500).json({ error: 'ऑर्डर क्लेम नहीं हो सका।' });
  }
});

app.post('/api/rider/status', riderApiLimiter, requireRider, async (req, res) => {
  try {
    const online = !!(req.body && req.body.online === true);
    const now = new Date();
    await Rider.updateOne(
      { _id: req.rider._id },
      { $set: { isOnline: online, lastSeenAt: now, onlineChangedAt: now } }
    );
    res.json({ ok: true, isOnline: online });
  } catch (err) {
    console.error('POST /api/rider/status error:', err);
    res.status(500).json({ error: 'Failed to update status.' });
  }
});

app.post('/api/rider/ping', riderApiLimiter, requireRider, async (req, res) => {
  try {
    await Rider.updateOne({ _id: req.rider._id }, { $set: { lastSeenAt: new Date() } });
    res.json({ ok: true });
  } catch (err) {
    res.status(500).json({ error: 'Failed.' });
  }
});

function buildRiderAssignedOrderBaseFilter(req, orderId) {
  if (req.rider && req.rider.isPoolRider) {
    return { _id: orderId, 'assignedRider.riderId': req.rider._id };
  }
  return { _id: orderId, shopId: req.rider.shopId, 'assignedRider.riderId': req.rider._id };
}

app.post('/api/rider/orders/:id/pickup', riderApiLimiter, requireRider, validateObjectId, async (req, res) => {
  try {
    const base = buildRiderAssignedOrderBaseFilter(req, req.params.id);
    const existing = await Order.findOne(base).select('status').lean();
    if (!existing) return res.status(404).json({ error: 'Order not found.' });
    if (existing.status === 'Out for Delivery') return res.json({ ok: true, status: 'Out for Delivery' });
    if (!['Accepted', 'Cooking', 'Packing', 'Ready for Pickup'].includes(existing.status)) {
      return res.status(409).json({ code: 'NOT_READY', error: 'ऑर्डर दुकान से पिकअप के लिए उपलब्ध नहीं है।' });
    }
    const updated = await Order.findOneAndUpdate(
      { ...base, status: existing.status },
      { $set: { status: 'Out for Delivery' } },
      { returnDocument: 'after' }
    ).lean();
    if (!updated) return res.status(409).json({ error: 'Order status changed. Please refresh.' });
    await settleOrderPlatformFee(updated._id, 'Out for Delivery').catch((e) => console.error('Rider pickup fee error:', e));
    dispatchWebPushFilter({ role: 'CUSTOMER', phone: updated.phone }, { type: 'ORDER_STATUS', title: `🛵 आपका ऑर्डर रास्ते में है! (${updated.orderNumber})`, body: 'डिलीवरी पार्टनर निकल चुका है। कृपया डिलीवरी पर अपना 4-अंकों का कोड तैयार रखें।', url: '/?trackOrder=1', tag: `ord-status-${updated.orderNumber}`, vibrate: [250, 120, 250] }, { urgency: 'high', ttl: 7200 }).catch(() => {});
    res.json({ ok: true, status: 'Out for Delivery' });
  } catch (err) {
    console.error('POST /api/rider/orders/:id/pickup error:', err);
    res.status(500).json({ error: 'Failed to update order.' });
  }
});

app.post('/api/rider/orders/:id/deliver', riderDeliverLimiter, requireRider, validateObjectId, async (req, res) => {
  try {
    const base = buildRiderAssignedOrderBaseFilter(req, req.params.id);
    const order = await Order.findOne(base).select('+deliveryCodeEnc').lean();
    if (!order) return res.status(404).json({ error: 'Order not found.' });
    if (order.status === 'Delivered') return res.status(409).json({ code: 'ALREADY_DELIVERED', error: 'Order is already delivered.' });
    if (order.status !== 'Out for Delivery') {
      return res.status(409).json({ code: 'NOT_PICKED_UP', error: 'Please mark the order as picked up first.' });
    }

    const now = Date.now();
    if (order.deliveryCodeRequired) {
      if (order.deliveryCodeBlocked) {
        return res.status(423).json({
          code: 'CODE_BLOCKED',
          error: 'Too many wrong codes. Please contact Super Admin to complete this delivery.',
        });
      }
      if (order.deliveryCodeLockedUntil && new Date(order.deliveryCodeLockedUntil).getTime() > now) {
        return res.status(429).json({
          code: 'CODE_LOCKED',
          error: 'Code entry is locked for a while because of wrong attempts.',
          retryAfterSec: Math.ceil((new Date(order.deliveryCodeLockedUntil).getTime() - now) / 1000),
        });
      }
      const entered = normalizeDeliveryCode(req.body && req.body.code);
      if (!entered) {
        return res.status(400).json({ code: 'CODE_FORMAT', error: 'Enter the 4-digit code shown on the customer\'s screen.' });
      }
      const expected = decryptCustomerPinForAdmin(order.deliveryCodeEnc);
      if (!expected) {
        return res.status(409).json({
          code: 'CODE_UNAVAILABLE',
          error: 'Code could not be verified. Please contact Super Admin to complete this delivery.',
        });
      }
      const attempt = await reserveDeliveryCodeAttempt(base, now);
      if (!attempt) {
        const current = await Order.findOne(base).select('deliveryCodeBlocked deliveryCodeLockedUntil deliveryCodeFails').lean();
        if (!current) return res.status(409).json({ error: 'Order status changed. Please refresh.' });
        if (current.deliveryCodeBlocked) return res.status(423).json({ code: 'CODE_BLOCKED', error: 'Too many wrong codes. Please contact Super Admin to complete this delivery.' });
        const lockUntil = current.deliveryCodeLockedUntil ? new Date(current.deliveryCodeLockedUntil).getTime() : 0;
        if (lockUntil > now || Number(current.deliveryCodeFails || 0) >= DELIVERY_CODE_MAX_FAILS) {
          return res.status(429).json({ code: 'CODE_LOCKED', error: 'Code entry is locked for a while because of wrong attempts.', retryAfterSec: Math.max(1, Math.ceil(((lockUntil || (now + DELIVERY_CODE_LOCK_MS)) - now) / 1000)) });
        }
        return res.status(409).json({ error: 'Order status changed. Please refresh.' });
      }
      if (!safeCompareStrings(entered, expected)) {
        if (attempt.deliveryCodeFails >= DELIVERY_CODE_MAX_FAILS) {
          const hardBlock = attempt.deliveryCodeTotalFails >= DELIVERY_CODE_HARD_BLOCK_FAILS;
          await Order.updateOne(
            { $and: [base, { deliveryCodeFails: attempt.deliveryCodeFails }] },
            { $set: {
              deliveryCodeFails: 0,
              deliveryCodeBlocked: hardBlock,
              deliveryCodeLockedUntil: new Date(now + (hardBlock ? 100 * 365 * 24 * 60 * 60 * 1000 : DELIVERY_CODE_LOCK_MS)),
            } }
          );
          if (hardBlock) {
            return res.status(423).json({
              code: 'CODE_BLOCKED',
              error: 'Too many wrong codes. Please contact Super Admin to complete this delivery.',
            });
          }
          return res.status(429).json({
            code: 'CODE_LOCKED',
            error: 'Wrong code 4 times. Code entry is locked for 15 minutes.',
            retryAfterSec: Math.ceil(DELIVERY_CODE_LOCK_MS / 1000),
          });
        }
        return res.status(400).json({
          code: 'CODE_WRONG',
          error: 'Wrong code.',
          attemptsLeft: Math.max(0, DELIVERY_CODE_MAX_FAILS - attempt.deliveryCodeFails),
        });
      }
      await Order.updateOne(
        { $and: [base, { deliveryCodeFails: attempt.deliveryCodeFails }] },
        { $set: { deliveryCodeFails: 0 } }
      );
    }

    const requestedMode = req.body && ['Cash', 'UPI'].includes(req.body.paymentMode) ? req.body.paymentMode : '';
    const paymentMode = requestedMode || (order.paymentCollectedMode && order.paymentCollectedMode !== 'Pending' ? order.paymentCollectedMode : 'Cash');
    const updated = await Order.findOneAndUpdate(
      { ...base, status: 'Out for Delivery' },
      {
        $set: {
          status: 'Delivered',
          paymentCollectedMode: paymentMode,
          deliveredVia: order.deliveryCodeRequired ? 'RiderCode' : 'Rider',
          deliveredAtReal: new Date(),
          deliveryCodeFails: 0,
          statusSchedule: {
            cookingAt: null,
            outForDeliveryAt: null,
            deliveredAt: null,
            etaEndsAt: null,
            noteHi: '',
            noteEn: '',
            updatedAt: null,
          },
        },
      },
      { returnDocument: 'after' }
    ).lean();
    if (!updated) return res.status(409).json({ error: 'Order status changed. Please refresh.' });

    await settleOrderPlatformFee(updated._id, 'Delivered').catch((e) => console.error('Rider deliver fee error:', e));
    if (updated.shopId) {
      await Shop.updateOne({ _id: updated.shopId }, { $inc: { totalOrdersDelivered: 1 } }).catch(() => {});
      invalidatePublicReadCache(updated.shopId);
    }
    res.json({ ok: true, order: maskedRiderOrder(updated) });
  } catch (err) {
    console.error('POST /api/rider/orders/:id/deliver error:', err);
    res.status(500).json({ error: 'Failed to complete delivery.' });
  }
});

// --- PROFIT, CASH vs UPI & EXPENSES ANALYTICS (IST Timezone Aware) ---

app.get('/api/admin/analytics', requireAdmin, async (req, res) => {
  try {
    const IST_OFFSET_MS = 5.5 * 60 * 60 * 1000;
    const nowIst = new Date(Date.now() + IST_OFFSET_MS);
    const startOfTodayIstInUtc = new Date(
      Date.UTC(nowIst.getUTCFullYear(), nowIst.getUTCMonth(), nowIst.getUTCDate()) - IST_OFFSET_MS
    );
    const startOfMonthIstInUtc = new Date(
      Date.UTC(nowIst.getUTCFullYear(), nowIst.getUTCMonth(), 1) - IST_OFFSET_MS
    );

    const buildOrderGroupStage = () => ({
      $group: {
        _id: null,
        deliveredCount: { $sum: 1 },
        foodSales: { $sum: { $ifNull: ['$subtotal', 0] } },
        discountsGiven: { $sum: { $ifNull: ['$discountAmount', 0] } },
        deliveryChargesCollected: { $sum: { $ifNull: ['$deliveryCharge', 0] } },
        extraFeesCollected: {
          $sum: {
            $add: [
              { $ifNull: ['$packagingCharge', 0] },
              { $ifNull: ['$handlingFee', 0] },
              { $ifNull: ['$smallCartFee', 0] },
              { $ifNull: ['$customerPlatformFee', 0] },
            ],
          },
        },
        totalSales: { $sum: { $subtract: [{ $ifNull: ['$subtotal', 0] }, { $ifNull: ['$discountAmount', 0] }] } },
        platformFeesDeducted: {
          $sum: {
            $cond: [
              { $or: [{ $eq: ['$platformFeeDeducted', true] }, { $eq: ['$status', 'Delivered'] }] },
              { $ifNull: ['$platformFee', 0] },
              0,
            ],
          },
        },
        totalMakingCost: { $sum: { $ifNull: ['$totalMakingCost', 0] } },
        cashSales: {
          $sum: { $cond: [{ $eq: ['$paymentCollectedMode', 'Cash'] }, { $ifNull: ['$totalAmount', 0] }, 0] },
        },
        upiSales: {
          $sum: { $cond: [{ $eq: ['$paymentCollectedMode', 'UPI'] }, { $ifNull: ['$totalAmount', 0] }, 0] },
        },
        pendingSales: {
          $sum: { $cond: [{ $eq: ['$paymentCollectedMode', 'Pending'] }, { $ifNull: ['$totalAmount', 0] }, 0] },
        },
      },
    });

    const [orderAggRes, expenseAggRes, statusCountsRaw] = await Promise.all([
      Order.aggregate([
        { $match: { shopId: req.scopedShopId, status: 'Delivered' } },
        {
          $facet: {
            today: [{ $match: { createdAt: { $gte: startOfTodayIstInUtc } } }, buildOrderGroupStage()],
            month: [{ $match: { createdAt: { $gte: startOfMonthIstInUtc } } }, buildOrderGroupStage()],
            total: [buildOrderGroupStage()],
            topItems: [
              { $unwind: '$items' },
              {
                $group: {
                  _id: { $ifNull: ['$items.nameEn', '$items.nameHi'] },
                  nameHi: { $first: '$items.nameHi' },
                  nameEn: { $first: '$items.nameEn' },
                  qtySold: { $sum: { $ifNull: ['$items.quantity', 0] } },
                  revenue: {
                    $sum: {
                      $multiply: [
                        { $ifNull: ['$items.sellingPrice', 0] },
                        { $ifNull: ['$items.quantity', 0] },
                      ],
                    },
                  },
                  cost: {
                    $sum: {
                      $multiply: [
                        { $ifNull: ['$items.makingCost', 0] },
                        { $ifNull: ['$items.quantity', 0] },
                      ],
                    },
                  },
                },
              },
              { $addFields: { profit: { $subtract: ['$revenue', '$cost'] } } },
              { $sort: { qtySold: -1 } },
              { $limit: 10 },
              { $project: { _id: 0, nameHi: 1, nameEn: 1, qtySold: 1, revenue: 1, cost: 1, profit: 1 } },
            ],
          },
        },
      ]),
      Expense.aggregate([
        { $match: { shopId: req.scopedShopId } },
        {
          $facet: {
            today: [
              { $match: { expenseDate: { $gte: startOfTodayIstInUtc } } },
              { $group: { _id: null, totalExpenses: { $sum: { $ifNull: ['$amount', 0] } } } },
            ],
            month: [
              { $match: { expenseDate: { $gte: startOfMonthIstInUtc } } },
              { $group: { _id: null, totalExpenses: { $sum: { $ifNull: ['$amount', 0] } } } },
            ],
            total: [{ $group: { _id: null, totalExpenses: { $sum: { $ifNull: ['$amount', 0] } } } }],
          },
        },
      ]),
      Order.aggregate([
        { $match: { shopId: req.scopedShopId } },
        { $group: { _id: '$status', count: { $sum: 1 } } },
      ]),
    ]);

    const orderFacet = (orderAggRes && orderAggRes[0]) || {};
    const expFacet = (expenseAggRes && expenseAggRes[0]) || {};

    const formatSummary = (ordArr, expArr) => {
      const o = (ordArr && ordArr[0]) || {};
      const e = (expArr && expArr[0]) || {};
      const deliveredCount = o.deliveredCount || 0;
      const foodSales = o.foodSales || 0;
      const discountsGiven = o.discountsGiven || 0;
      const deliveryChargesCollected = o.deliveryChargesCollected || 0;
      const extraFeesCollected = o.extraFeesCollected || 0;
      const totalSales = o.totalSales || 0;
      const cashSales = o.cashSales || 0;
      const upiSales = o.upiSales || 0;
      const pendingSales = o.pendingSales || 0;
      const totalMakingCost = o.totalMakingCost || 0;
      const platformFeesDeducted = o.platformFeesDeducted || 0;
      const totalExpenses = e.totalExpenses || 0;
      const grossProfit = totalSales - totalMakingCost;
      const netProfit = grossProfit - platformFeesDeducted - totalExpenses;
      const grossMarginPercent = totalSales > 0 ? Number(((grossProfit / totalSales) * 100).toFixed(1)) : 0;
      const marginPercent = totalSales > 0 ? Number(((netProfit / totalSales) * 100).toFixed(1)) : 0;

      return {
        deliveredCount,
        foodSales,
        discountsGiven,
        deliveryChargesCollected,
        extraFeesCollected,
        totalSales,
        cashSales,
        upiSales,
        pendingSales,
        totalMakingCost,
        platformFeesDeducted,
        grossProfit,
        grossMarginPercent,
        totalExpenses,
        netProfit,
        marginPercent,
      };
    };

    const statusCounts = {
      Pending: 0,
      Accepted: 0,
      Cooking: 0,
      Packing: 0,
      'Ready for Pickup': 0,
      'Out for Delivery': 0,
      Delivered: 0,
      Cancelled: 0,
    };
    for (const row of statusCountsRaw) {
      if (row._id in statusCounts) statusCounts[row._id] = row.count;
    }

    res.json({
      today: formatSummary(orderFacet.today, expFacet.today),
      month: formatSummary(orderFacet.month, expFacet.month),
      total: formatSummary(orderFacet.total, expFacet.total),
      topItems: orderFacet.topItems || [],
      statusCounts,
    });
  } catch (err) {
    console.error('GET /api/admin/analytics error:', err);
    res.status(500).json({ error: 'Failed to compute analytics.' });
  }
});

// --- DAILY EXPENSES MANAGER ---

app.get('/api/admin/expenses', requireAdmin, async (req, res) => {
  try {
    const expenses = await Expense.find({ shopId: req.scopedShopId }).sort({ expenseDate: -1, createdAt: -1 }).limit(150).lean();
    res.json({ expenses });
  } catch (err) {
    console.error('GET /api/admin/expenses error:', err);
    res.status(500).json({ error: 'Failed to load expenses.' });
  }
});

app.post('/api/admin/expenses', requireAdmin, async (req, res) => {
  try {
    const { title, category, amount, note, expenseDate } = req.body || {};
    const numAmount = Number(amount);
    if (!title || amount === undefined || !Number.isFinite(numAmount) || numAmount < 0) {
      return res.status(400).json({ error: 'Expense title and valid amount are required.' });
    }
    let parsedExpenseDate = new Date();
    if (expenseDate) {
      const dt = new Date(expenseDate);
      if (Number.isNaN(dt.getTime())) {
        return res.status(400).json({ error: 'Invalid expense date.' });
      }
      parsedExpenseDate = dt;
    }
    const allowedCats = ['Gas/Fuel', 'Ingredients', 'Packaging', 'Delivery/Petrol', 'Staff', 'Other'];
    const expense = await Expense.create({
      shopId: req.scopedShopId,
      title: String(title).trim().slice(0, 120),
      category: allowedCats.includes(category) ? category : 'Other',
      amount: numAmount,
      note: note ? String(note).trim().slice(0, 200) : '',
      expenseDate: parsedExpenseDate,
    });
    res.status(201).json({ expense });
  } catch (err) {
    if (err && err.name === 'ValidationError') return res.status(400).json({ error: 'Invalid expense details.' });
    console.error('POST /api/admin/expenses error:', err);
    res.status(500).json({ error: 'Failed to add expense.' });
  }
});

app.delete('/api/admin/expenses/:id', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const deleted = await Expense.findOneAndDelete({ _id: req.params.id, shopId: req.scopedShopId }).lean();
    if (!deleted) return res.status(404).json({ error: 'Expense not found.' });
    res.json({ deletedId: req.params.id });
  } catch (err) {
    console.error('DELETE /api/admin/expenses/:id error:', err);
    res.status(500).json({ error: 'Failed to delete expense.' });
  }
});

// --- CUSTOMERS CRM DIRECTORY ---

app.get('/api/super/customer-phone-change-requests', requireSuperAdmin, async (req, res) => {
  try {
    const accounts = await CustomerAccount.find({ 'mobileChangeRequest.status': 'PENDING' })
      .select('phone googleName googleEmail customerName mobileChangeRequest createdAt')
      .sort({ 'mobileChangeRequest.requestedAt': 1 }).limit(250).lean();
    res.json({ requests: accounts.map((a) => ({ accountId: String(a._id), primaryPhone: a.phone, requestedPhone: a.mobileChangeRequest?.requestedPhone || '', googleName: a.googleName || '', email: a.googleEmail || '', displayName: a.customerName || '', requestedAt: a.mobileChangeRequest?.requestedAt || null })) });
  } catch (err) {
    console.error('GET phone-change requests error:', err);
    res.status(500).json({ error: 'मोबाइल बदलाव अनुरोध लोड नहीं हुए।' });
  }
});

app.post('/api/super/customer-phone-change-requests/:id/review', requireSuperAdmin, validateObjectId, async (req, res) => {
  try {
    const decision = String(req.body?.decision || '').toUpperCase();
    const note = String(req.body?.note || '').trim().slice(0, 240);
    if (!['APPROVE', 'REJECT'].includes(decision)) return res.status(400).json({ error: 'Review decision APPROVE या REJECT होना चाहिए।' });
    const account = await CustomerAccount.findOne({ _id: req.params.id, 'mobileChangeRequest.status': 'PENDING' }).lean();
    if (!account) return res.status(404).json({ error: 'Pending request नहीं मिला।' });
    const requestedPhone = normalizeIndianPhone(account.mobileChangeRequest?.requestedPhone || '');
    if (!requestedPhone) return res.status(400).json({ error: 'Request में सही मोबाइल नंबर नहीं है।' });
    if (decision === 'APPROVE') {
      const conflict = await CustomerAccount.exists({ _id: { $ne: account._id }, $or: [{ phone: requestedPhone }, { secondaryPhone: requestedPhone }] });
      if (conflict) return res.status(409).json({ error: 'यह नंबर review के दौरान किसी दूसरे खाते से जुड़ गया।' });
      const update = await CustomerAccount.updateOne(
        { _id: account._id, mobileChangeUsed: { $ne: true }, $or: [{ secondaryPhone: { $exists: false } }, { secondaryPhone: '' }], 'mobileChangeRequest.status': 'PENDING', 'mobileChangeRequest.requestedPhone': requestedPhone },
        { $set: { secondaryPhone: requestedPhone, mobileChangeUsed: true, 'mobileChangeRequest.status': 'APPROVED', 'mobileChangeRequest.reviewedAt': new Date(), 'mobileChangeRequest.reviewedBy': String(req.admin?.sub || 'SUPER_ADMIN'), 'mobileChangeRequest.reviewNote': note } }
      );
      if (!update.modifiedCount) return res.status(409).json({ error: 'Request बदली जा चुकी है; refresh करके दोबारा जाँचें।' });
    } else {
      const rejected = await CustomerAccount.updateOne({ _id: account._id, 'mobileChangeRequest.status': 'PENDING' }, { $set: { 'mobileChangeRequest.status': 'REJECTED', 'mobileChangeRequest.reviewedAt': new Date(), 'mobileChangeRequest.reviewedBy': String(req.admin?.sub || 'SUPER_ADMIN'), 'mobileChangeRequest.reviewNote': note } });
      if (!rejected.modifiedCount) return res.status(409).json({ error: 'Request बदल चुकी है; refresh करके दोबारा जाँचें।' });
    }
    res.json({ ok: true, decision, primaryPhone: account.phone, secondaryPhone: decision === 'APPROVE' ? requestedPhone : '' });
  } catch (err) {
    if (err?.code === 11000) return res.status(409).json({ error: 'यह मोबाइल नंबर पहले से किसी खाते के साथ जुड़ा है।' });
    console.error('POST customer phone-change review error:', err);
    res.status(500).json({ error: 'Review सेव नहीं हो पाया।' });
  }
});

app.get('/api/admin/customers', requireSuperAdmin, async (req, res) => {
  try {
    const [agg, blockedDocs] = await Promise.all([
      Order.aggregate([
        { $match: req.admin?.role === 'SUPER_ADMIN' ? {} : { shopId: req.scopedShopId } },
        { $sort: { createdAt: -1 } },
        {
          $group: {
            _id: '$phone',
            customerName: { $first: '$customerName' },
            lastAddress: { $first: '$address' },
            lastOrderAt: { $first: '$createdAt' },
            totalOrders: { $sum: 1 },
            deliveredOrders: { $sum: { $cond: [{ $eq: ['$status', 'Delivered'] }, 1, 0] } },
            cancelledOrders: { $sum: { $cond: [{ $eq: ['$status', 'Cancelled'] }, 1, 0] } },
            totalSpent: { $sum: { $cond: [{ $eq: ['$status', 'Delivered'] }, '$totalAmount', 0] } },
          },
        },
        { $sort: { lastOrderAt: -1 } },
        { $limit: 300 },
      ]),
      BlockedNumber.find({ $or: [{ shopId: null }, { shopId: req.scopedShopId }] }).select('phone').lean(),
    ]);

    const isSuper = req.admin?.role === 'SUPER_ADMIN';
    const blockedSet = new Set(blockedDocs.map((b) => b.phone));
    const customerPhones = agg.map((c) => c._id).filter(Boolean);
    const accounts = isSuper
      ? await CustomerAccount.find({}).lean()
      : customerPhones.length ? await CustomerAccount.find({ phone: { $in: customerPhones } }).lean() : [];
    const accountMap = new Map(accounts.map((a) => [a.phone, a]));
    const merged = new Map(agg.filter((c) => c._id).map((c) => [c._id, c]));
    if (isSuper) {
      for (const a of accounts) {
        if (!merged.has(a.phone)) merged.set(a.phone, { _id: a.phone, customerName: a.customerName || '', lastAddress: '', lastOrderAt: a.createdAt || null, totalOrders: 0, deliveredOrders: 0, cancelledOrders: 0, totalSpent: 0 });
      }
    }
    const customers = [...merged.values()].map((c) => {
      const account = accountMap.get(c._id);
      const hasPin = !!(account && account.pinHash);
      const row = {
        phone: c._id,
        customerName: account?.customerName || c.customerName || '',
        lastAddress: c.lastAddress || '',
        lastOrderAt: c.lastOrderAt || account?.createdAt || null,
        totalOrders: Number(c.totalOrders || 0),
        deliveredOrders: Number(c.deliveredOrders || 0),
        cancelledOrders: Number(c.cancelledOrders || 0),
        totalSpent: Number(c.totalSpent || 0),
        isBlocked: blockedSet.has(c._id),
        accountExists: !!account,
        hasPin,
        pinSetAt: isSuper && account ? account.updatedAt : null,
        pinLocked: isSuper && !!(account && account.lockedUntil && new Date(account.lockedUntil) > new Date()),
      };
      if (isSuper) Object.assign(row, {
        googleName: account?.googleName || '',
        displayName: account?.customerName || c.customerName || '',
        loginEmail: account?.googleEmail || '',
        secondaryPhone: account?.secondaryPhone || '',
        passwordSet: Boolean(account?.passwordHash),
        mobileChangeUsed: Boolean(account?.mobileChangeUsed),
        mobileChangeRequestStatus: account?.mobileChangeRequest?.status || '',
      });
      return row;
    });
    customers.sort((a, b) => new Date(b.lastOrderAt || 0) - new Date(a.lastOrderAt || 0));

    res.json({ customers });
  } catch (err) {
    console.error('GET /api/admin/customers error:', err);
    res.status(500).json({ error: 'Failed to load customers.' });
  }
});

// Super Admin-only, phone-scoped permanent customer erasure.
// Orders are removed across all shops; blocked-number policy is intentionally preserved.
app.get('/api/super/customers/:phone/erase-summary', requireSuperAdmin, async (req, res) => {
  try {
    const phone = normalizeIndianPhone(req.params.phone || '');
    if (!phone) return res.status(400).json({ error: 'Valid 10-digit Indian mobile number is required.' });
    const account = await CustomerAccount.findOne({ phone }).select('customerName googleSub').lean();
    const deviceFilter = account && account.googleSub
      ? { $or: [{ phones: phone }, { googleSubs: account.googleSub }] }
      : { phones: phone };
    const [orderCount, deviceCount, pushCount] = await Promise.all([
      Order.countDocuments({ phone }),
      DeviceBinding.countDocuments(deviceFilter),
      PushSubscription.countDocuments({ role: 'CUSTOMER', phone }),
    ]);
    const found = !!account || orderCount > 0 || deviceCount > 0 || pushCount > 0;
    if (!found) return res.status(404).json({ error: 'No customer data found for this mobile number.' });
    res.json({
      phone,
      customerName: account?.customerName || '',
      accountExists: !!account,
      orderCount,
      deviceBindingCount: deviceCount,
      pushSubscriptionCount: pushCount,
    });
  } catch (err) {
    console.error('GET /api/super/customers/:phone/erase-summary error:', err);
    res.status(500).json({ error: 'Failed to inspect customer data.' });
  }
});

app.delete('/api/super/customers/:phone', requireSuperAdmin, async (req, res) => {
  try {
    const phone = normalizeIndianPhone(req.params.phone || '');
    const confirmedPhone = normalizeIndianPhone(req.body && req.body.confirmPhone);
    if (!phone) return res.status(400).json({ error: 'Valid 10-digit Indian mobile number is required.' });
    if (!confirmedPhone || confirmedPhone !== phone) {
      return res.status(400).json({ error: 'Type the same mobile number to confirm permanent deletion.' });
    }

    const session = await mongoose.startSession();
    let result = null;
    try {
      await session.withTransaction(async () => {
        const account = await CustomerAccount.findOne({ phone }).select('googleSub').session(session).lean();
        const deviceFilter = account && account.googleSub
          ? { $or: [{ phones: phone }, { googleSubs: account.googleSub }] }
          : { phones: phone };
        const linkedDevices = await DeviceBinding.find(deviceFilter).select('_id').session(session).lean();
        const deviceIds = linkedDevices.map((d) => d._id);
        const orderResult = await Order.deleteMany({ phone }, { session });
        const accountResult = await CustomerAccount.deleteOne({ phone }, { session });
        const pushResult = await PushSubscription.deleteMany({ role: 'CUSTOMER', phone }, { session });
        let deviceResult = { deletedCount: 0 };
        if (deviceIds.length) {
          const pull = { phones: phone };
          if (account && account.googleSub) pull.googleSubs = account.googleSub;
          await DeviceBinding.updateMany({ _id: { $in: deviceIds } }, { $pull: pull }, { session });
          deviceResult = await DeviceBinding.deleteMany({
            _id: { $in: deviceIds },
            phones: { $size: 0 },
            googleSubs: { $size: 0 },
          }, { session });
        }
        result = {
          deletedOrders: orderResult.deletedCount || 0,
          deletedAccount: accountResult.deletedCount || 0,
          deletedPushSubscriptions: pushResult.deletedCount || 0,
          deletedDeviceBindings: deviceResult.deletedCount || 0,
          detachedDeviceBindings: Math.max(0, deviceIds.length - (deviceResult.deletedCount || 0)),
        };
      }, { readPreference: 'primary' });
    } finally {
      await session.endSession();
    }
    if (!result || !(result.deletedOrders || result.deletedAccount || result.deletedPushSubscriptions || result.deletedDeviceBindings || result.detachedDeviceBindings)) {
      return res.status(404).json({ error: 'No customer data found for this mobile number.' });
    }
    res.json({ ok: true, phone, ...result, blockedNumberPolicyPreserved: true });
  } catch (err) {
    console.error('DELETE /api/super/customers/:phone error:', err);
    // No non-transactional fallback: a transaction error must not leave a partial erasure.
    res.status(500).json({ error: 'Customer deletion failed; no partial deletion was committed. Verify MongoDB transaction support.' });
  }
});

app.post('/api/admin/customers/:phone/pin', requireSuperAdmin, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone(req.params.phone || '');
    if (!cleanPhone) {
      return res.status(400).json({ error: 'Valid 10-digit Indian mobile number is required.' });
    }
    if (req.admin.role === 'VENDOR' && !(await Order.exists({ phone: cleanPhone, shopId: req.scopedShopId }))) {
      return res.status(404).json({ error: 'Customer not found for this shop.' });
    }
    let plainPin = normalizeCustomerPin(req.body && req.body.pin);
    if (!plainPin) {
      plainPin = String(crypto.randomInt(1000, 10000));
    }
    const newPinHash = hashCustomerPin(plainPin);
    await CustomerAccount.findOneAndUpdate(
      { phone: cleanPhone },
      {
        $set: {
          phone: cleanPhone,
          pinHash: newPinHash,
          pinCipher: encryptCustomerPinForAdmin(plainPin),
          failedAttempts: 0,
          lockedUntil: null,
          lastVerifiedAt: new Date(),
        },
      },
      { upsert: true, returnDocument: 'after' }
    );
    res.json({ phone: cleanPhone, pin: plainPin, hasPin: true });
  } catch (err) {
    console.error('POST /api/admin/customers/:phone/pin error:', err);
    res.status(500).json({ error: 'Failed to set customer PIN.' });
  }
});

// --- COUPONS & PROMO OFFERS MANAGER ---
function isDeliveryWaiverCoupon(c) {
  return Boolean(c && (
    c.applyTarget === 'FREE_DELIVERY' ||
    c.applyTarget === 'BOTH' ||
    c.discountType === 'FREE_DELIVERY' ||
    c.freeDeliveryIncluded === true
  ));
}

app.get('/api/admin/coupons', requireAdmin, async (req, res) => {
  try {
    const coupons = await Coupon.find({ shopId: req.scopedShopId }).sort({ createdAt: -1 }).lean();
    res.json({ coupons, serverNow: new Date().toISOString() });
  } catch (err) {
    console.error('GET /api/admin/coupons error:', err);
    res.status(500).json({ error: 'Failed to load coupons.' });
  }
});

app.post('/api/admin/coupons', requireAdmin, async (req, res) => {
  try {
    const {
      code,
      titleHi,
      titleEn,
      applyTarget,
      discountType,
      discountValue,
      minOrderAmount,
      maxDiscount,
      freeDeliveryIncluded,
      applicableCategories,
      applicableItemIds,
      usageLimit,
      perUserLimit,
      firstOrderOnly,
      showOnStorefront,
      expiresAt,
      isActive,
    } = req.body || {};
    const cleanCode = typeof code === 'string' ? code.trim().toUpperCase().replace(/[^A-Z0-9_-]/g, '') : '';
    if (cleanCode.length < 3) {
      return res.status(400).json({ error: 'Coupon code must be at least 3 alphanumeric characters.' });
    }
    if (!['FLAT', 'PERCENT', 'FREE_DELIVERY'].includes(discountType)) {
      return res.status(400).json({ error: 'Invalid discount type.' });
    }

    const cleanTarget = ['ITEMS', 'FREE_DELIVERY', 'BOTH'].includes(applyTarget)
      ? applyTarget
      : discountType === 'FREE_DELIVERY'
      ? 'FREE_DELIVERY'
      : freeDeliveryIncluded
      ? 'BOTH'
      : 'ITEMS';

    if (req.admin.role !== 'SUPER_ADMIN' && (
      cleanTarget === 'FREE_DELIVERY' || cleanTarget === 'BOTH' ||
      discountType === 'FREE_DELIVERY' || Boolean(freeDeliveryIncluded)
    )) {
      return res.status(403).json({ code: 'SUPER_ADMIN_ONLY_FREE_DELIVERY', error: 'मुफ़्त डिलीवरी कूपन केवल Super Admin ही बना सकते हैं।' });
    }

    const numVal = Math.max(0, Number(discountValue) || 0);
    if (cleanTarget !== 'FREE_DELIVERY' && discountType === 'PERCENT' && (numVal <= 0 || numVal > 100)) {
      return res.status(400).json({ error: 'Percentage discount must be between 1 and 100.' });
    }

    let parsedExpiry = null;
    if (expiresAt) {
      const dt = new Date(expiresAt);
      if (Number.isNaN(dt.getTime())) {
        return res.status(400).json({ error: 'Invalid expiry date.' });
      }
      parsedExpiry = dt;
    }

    const cleanCats = Array.isArray(applicableCategories)
      ? [...new Set(applicableCategories.map((c) => String(c).trim()).filter(Boolean))]
      : [];
    const rawItemIds = Array.isArray(applicableItemIds) ? applicableItemIds.map((id) => String(id)) : [];
    if (rawItemIds.some((id) => !mongoose.Types.ObjectId.isValid(id))) {
      return res.status(400).json({ error: 'कूपन आइटम सूची अमान्य है।' });
    }
    const cleanItemIds = [...new Set(rawItemIds)];
    if (cleanItemIds.length) {
      const ownedItemCount = await MenuItem.countDocuments({ _id: { $in: cleanItemIds }, shopId: req.scopedShopId });
      if (ownedItemCount !== cleanItemIds.length) {
        return res.status(400).json({ error: 'कूपन में केवल इसी दुकान के आइटम चुने जा सकते हैं।' });
      }
    }

    const coupon = await Coupon.create({
      shopId: req.scopedShopId,
      code: cleanCode,
      titleHi: titleHi ? String(titleHi).trim().slice(0, 80) : '',
      titleEn: titleEn ? String(titleEn).trim().slice(0, 80) : '',
      applyTarget: cleanTarget,
      discountType: cleanTarget === 'FREE_DELIVERY' ? 'FREE_DELIVERY' : discountType,
      discountValue: cleanTarget === 'FREE_DELIVERY' ? 0 : numVal,
      minOrderAmount: Math.max(0, Number(minOrderAmount) || 0),
      maxDiscount: Math.max(0, Number(maxDiscount) || 0),
      freeDeliveryIncluded: cleanTarget === 'FREE_DELIVERY' || cleanTarget === 'BOTH' || Boolean(freeDeliveryIncluded),
      applicableCategories: cleanCats,
      applicableItemIds: cleanItemIds,
      usageLimit: Math.max(0, parseInt(usageLimit, 10) || 0),
      perUserLimit: Math.max(0, parseInt(perUserLimit, 10) || 0),
      firstOrderOnly: Boolean(firstOrderOnly),
      showOnStorefront: showOnStorefront !== undefined ? Boolean(showOnStorefront) : true,
      expiresAt: parsedExpiry,
      isActive: isActive !== undefined ? Boolean(isActive) : true,
    });
    invalidatePublicReadCache(req.scopedShopId);
    res.status(201).json({ coupon });
  } catch (err) {
    if (err.code === 11000) return res.status(400).json({ error: 'Coupon code already exists.' });
    console.error('POST /api/admin/coupons error:', err);
    res.status(500).json({ error: 'Failed to create coupon.' });
  }
});

app.put('/api/admin/coupons/:id', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const existingCoupon = await Coupon.findOne({ _id: req.params.id, shopId: req.scopedShopId }).lean();
    if (!existingCoupon) return res.status(404).json({ error: 'Coupon not found.' });
    if (req.admin.role !== 'SUPER_ADMIN' && isDeliveryWaiverCoupon(existingCoupon)) {
      return res.status(403).json({ code: 'SUPER_ADMIN_ONLY_FREE_DELIVERY', error: 'मुफ़्त डिलीवरी कूपन केवल Super Admin ही बदल सकते हैं।' });
    }

    const updates = {};
    if (req.body.code !== undefined) {
      const cleanCode = String(req.body.code || '').trim().toUpperCase().replace(/[^A-Z0-9_-]/g, '');
      if (cleanCode.length < 3) {
        return res.status(400).json({ error: 'Coupon code must be at least 3 alphanumeric characters.' });
      }
      updates.code = cleanCode;
    }
    if (req.body.applyTarget !== undefined && ['ITEMS', 'FREE_DELIVERY', 'BOTH'].includes(req.body.applyTarget)) {
      updates.applyTarget = req.body.applyTarget;
      updates.freeDeliveryIncluded = req.body.applyTarget === 'FREE_DELIVERY' || req.body.applyTarget === 'BOTH';
    }
    if (req.body.discountType !== undefined && ['FLAT', 'PERCENT', 'FREE_DELIVERY'].includes(req.body.discountType)) {
      updates.discountType = req.body.discountType;
    }
    if (updates.applyTarget === 'FREE_DELIVERY') {
      updates.discountType = 'FREE_DELIVERY';
      updates.discountValue = 0;
    }
    if (req.body.isActive !== undefined) updates.isActive = Boolean(req.body.isActive);
    if (req.body.showOnStorefront !== undefined) updates.showOnStorefront = Boolean(req.body.showOnStorefront);
    if (req.body.firstOrderOnly !== undefined) updates.firstOrderOnly = Boolean(req.body.firstOrderOnly);
    if (req.body.freeDeliveryIncluded !== undefined && req.body.applyTarget === undefined) {
      updates.freeDeliveryIncluded = Boolean(req.body.freeDeliveryIncluded);
    }
    if (req.body.discountValue !== undefined) updates.discountValue = Math.max(0, Number(req.body.discountValue) || 0);

    const finalTarget = updates.applyTarget !== undefined ? updates.applyTarget : existingCoupon.applyTarget;
    const finalType = updates.discountType !== undefined ? updates.discountType : existingCoupon.discountType;
    const finalFreeDelivery = updates.freeDeliveryIncluded !== undefined ? updates.freeDeliveryIncluded : existingCoupon.freeDeliveryIncluded;
    if (req.admin.role !== 'SUPER_ADMIN' && (
      finalTarget === 'FREE_DELIVERY' || finalTarget === 'BOTH' ||
      finalType === 'FREE_DELIVERY' || Boolean(finalFreeDelivery)
    )) {
      return res.status(403).json({ code: 'SUPER_ADMIN_ONLY_FREE_DELIVERY', error: 'मुफ़्त डिलीवरी कूपन केवल Super Admin ही चालू या सेट कर सकते हैं।' });
    }
    const finalValue = updates.discountValue !== undefined ? updates.discountValue : existingCoupon.discountValue;
    if (finalTarget !== 'FREE_DELIVERY' && finalType === 'PERCENT' && (finalValue <= 0 || finalValue > 100)) {
      return res.status(400).json({ error: 'Percentage discount must be between 1 and 100.' });
    }
    if (req.body.minOrderAmount !== undefined) updates.minOrderAmount = Math.max(0, Number(req.body.minOrderAmount) || 0);
    if (req.body.maxDiscount !== undefined) updates.maxDiscount = Math.max(0, Number(req.body.maxDiscount) || 0);
    if (req.body.usageLimit !== undefined) updates.usageLimit = Math.max(0, parseInt(req.body.usageLimit, 10) || 0);
    if (req.body.perUserLimit !== undefined) updates.perUserLimit = Math.max(0, parseInt(req.body.perUserLimit, 10) || 0);
    if (req.body.titleHi !== undefined) updates.titleHi = String(req.body.titleHi).trim().slice(0, 80);
    if (req.body.titleEn !== undefined) updates.titleEn = String(req.body.titleEn).trim().slice(0, 80);
    if (Array.isArray(req.body.applicableCategories)) {
      updates.applicableCategories = [...new Set(req.body.applicableCategories.map((c) => String(c).trim()).filter(Boolean))];
    }
    if (Array.isArray(req.body.applicableItemIds)) {
      const itemIds = [...new Set(req.body.applicableItemIds.map((id) => String(id)))];
      if (itemIds.some((id) => !mongoose.Types.ObjectId.isValid(id))) {
        return res.status(400).json({ error: 'कूपन आइटम सूची अमान्य है।' });
      }
      if (itemIds.length) {
        const ownedItemCount = await MenuItem.countDocuments({ _id: { $in: itemIds }, shopId: req.scopedShopId });
        if (ownedItemCount !== itemIds.length) {
          return res.status(400).json({ error: 'कूपन में केवल इसी दुकान के आइटम चुने जा सकते हैं।' });
        }
      }
      updates.applicableItemIds = itemIds;
    }
    if (req.body.expiresAt !== undefined) {
      if (req.body.expiresAt) {
        const dt = new Date(req.body.expiresAt);
        if (Number.isNaN(dt.getTime())) {
          return res.status(400).json({ error: 'Invalid expiry date.' });
        }
        updates.expiresAt = dt;
      } else {
        updates.expiresAt = null;
      }
    }
    const coupon = await Coupon.findOneAndUpdate(
      { _id: req.params.id, shopId: req.scopedShopId },
      updates,
      { returnDocument: 'after' }
    ).lean();
    if (!coupon) return res.status(404).json({ error: 'Coupon not found.' });
    invalidatePublicReadCache(req.scopedShopId);
    res.json({ coupon });
  } catch (err) {
    if (err.code === 11000) return res.status(400).json({ error: 'Coupon code already exists.' });
    console.error('PUT /api/admin/coupons/:id error:', err);
    res.status(500).json({ error: 'Failed to update coupon.' });
  }
});

app.delete('/api/admin/coupons/:id', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const existing = await Coupon.findOne({ _id: req.params.id, shopId: req.scopedShopId }).lean();
    if (!existing) return res.status(404).json({ error: 'Coupon not found.' });
    if (req.admin.role !== 'SUPER_ADMIN' && isDeliveryWaiverCoupon(existing)) {
      return res.status(403).json({ code: 'SUPER_ADMIN_ONLY_FREE_DELIVERY', error: 'मुफ़्त डिलीवरी कूपन केवल Super Admin ही हटा सकते हैं।' });
    }
    const deleted = await Coupon.findOneAndDelete({ _id: req.params.id, shopId: req.scopedShopId }).lean();
    if (!deleted) return res.status(404).json({ error: 'Coupon not found.' });
    invalidatePublicReadCache(req.scopedShopId);
    res.json({ deletedId: req.params.id });
  } catch (err) {
    console.error('DELETE /api/admin/coupons/:id error:', err);
    res.status(500).json({ error: 'Failed to delete coupon.' });
  }
});

// --- MENU & MARGIN MANAGER ---

app.get('/api/admin/menu', requireAdmin, async (req, res) => {
  try {
    const shopType = normalizeShopType(req.scopedShop && req.scopedShop.shopType);
    const rawMenu = await MenuItem.find({ shopId: req.scopedShopId }).sort({ sortOrder: 1, createdAt: 1 }).lean();
    const menu = rawMenu.map((it) => {
      const mainCat = normalizeMainCategory(it.category, shopType);
      const fixedDiet = normalizePublicItemDiet(it, mainCat, shopType);
      return {
        ...it,
        category: mainCat,
        dietType: fixedDiet.dietType,
        isVeg: fixedDiet.isVeg,
      };
    });
    res.json({ menu });
  } catch (err) {
    console.error('GET /api/admin/menu error:', err);
    res.status(500).json({ error: 'Failed to fetch admin menu.' });
  }
});

app.post('/api/admin/media/sign-upload', requireAdmin, async (req, res) => {
  try {
    const cfg = getCloudinaryConfig();
    if (!cfg.configured) {
      return res.status(503).json({
        error: 'Cloud media upload is not configured on the server yet. Set CLOUDINARY_CLOUD_NAME, CLOUDINARY_API_KEY, and CLOUDINARY_API_SECRET (or CLOUDINARY_URL).',
        code: 'MEDIA_NOT_CONFIGURED',
      });
    }
    if (!checkMediaSignRateLimit(req.scopedShopId)) {
      return res.status(429).json({ error: 'Too many photo upload requests. Please wait a few minutes.' });
    }
    const shopIdStr = String(req.scopedShopId || '').replace(/[^a-zA-Z0-9_-]/g, '');
    if (!shopIdStr) {
      return res.status(400).json({ error: 'Invalid shop context.' });
    }
    // Enforce ~40 KB client compression before issuing a signed Cloudinary upload ticket
    const reportedBytes = req.body && req.body.byteSize !== undefined ? Number(req.body.byteSize) : null;
    if (reportedBytes !== null && Number.isFinite(reportedBytes)) {
      if (reportedBytes <= 0 || reportedBytes > 65 * 1024) {
        return res.status(413).json({
          code: 'IMAGE_TOO_LARGE_FOR_QUOTA',
          error: 'फोटो 40–50 KB से बड़ी है। कृपया ऐप के ऑटो-कंप्रेसर से फोटो चुनें ताकि 25 GB स्टोरेज सुरक्षित रहे।',
        });
      }
    }
    const timestamp = Math.floor(Date.now() / 1000);
    const folder = `gaonrasoi/shops/${shopIdStr}/menu`;
    const publicId = `item_${timestamp}_${crypto.randomBytes(4).toString('hex')}`;
    const format = 'webp';
    const transformation = 'c_limit,w_520,h_520,q_auto:eco';
    const signature = signCloudinaryParams(
      { folder, format, public_id: publicId, timestamp, transformation },
      cfg.apiSecret
    );

    res.json({
      cloudName: cfg.cloudName,
      apiKey: cfg.apiKey,
      timestamp,
      folder,
      publicId,
      format,
      transformation,
      signature,
      uploadUrl: `https://api.cloudinary.com/v1_1/${encodeURIComponent(cfg.cloudName)}/image/upload`,
    });
  } catch (err) {
    console.error('POST /api/admin/media/sign-upload error:', err);
    res.status(500).json({ error: 'Failed to generate upload signature.' });
  }
});

// Strict Server-Verified Photo Upload Gate (Hard <= 45,056 bytes / 44 KB ceiling)
// Protects Cloudinary 25 GB free storage so oversized / uncompressed files can NEVER be uploaded.
const MAX_VERIFIED_PHOTO_BYTES = 44 * 1024; // 45,056 bytes (~40 KB target + small container margin)

app.post('/api/admin/media/upload', requireAdmin, async (req, res) => {
  try {
    const cfg = getCloudinaryConfig();
    if (!cfg.configured) {
      return res.status(503).json({
        error: 'Cloud media upload is not configured on the server yet. Set CLOUDINARY_CLOUD_NAME, CLOUDINARY_API_KEY, and CLOUDINARY_API_SECRET (or CLOUDINARY_URL).',
        code: 'MEDIA_NOT_CONFIGURED',
      });
    }
    if (!checkMediaSignRateLimit(req.scopedShopId)) {
      return res.status(429).json({ error: 'Too many photo upload requests. Please wait a few minutes.' });
    }
    const shopIdStr = String(req.scopedShopId || '').replace(/[^a-zA-Z0-9_-]/g, '');
    if (!shopIdStr) {
      return res.status(400).json({ error: 'Invalid shop context.' });
    }

    const rawDataUrl = String((req.body && req.body.dataUrl) || '').trim();
    const match = rawDataUrl.match(/^data:(image\/(?:webp|jpeg|jpg));base64,([A-Za-z0-9+/=\s]+)$/i);
    if (!match) {
      return res.status(400).json({
        code: 'INVALID_IMAGE_FORMAT',
        error: 'केवल कंप्रेस्ड WebP या JPEG फोटो ही स्वीकार्य है।',
      });
    }

    const mimeType = match[1].toLowerCase() === 'image/jpg' ? 'image/jpeg' : match[1].toLowerCase();
    const cleanB64 = match[2].replace(/\s+/g, '');
    const buf = Buffer.from(cleanB64, 'base64');

    if (!buf || buf.length < 64) {
      return res.status(400).json({ code: 'EMPTY_IMAGE', error: 'फोटो डेटा अधूरा या खाली है।' });
    }

    if (buf.length > MAX_VERIFIED_PHOTO_BYTES) {
      return res.status(413).json({
        code: 'IMAGE_TOO_LARGE_FOR_QUOTA',
        actualBytes: buf.length,
        maxBytes: MAX_VERIFIED_PHOTO_BYTES,
        error: `फोटो का साइज़ ${Math.ceil(buf.length / 1024)} KB है (अधिकतम सीमा 44 KB / ~40 KB)। स्टोरेज सुरक्षा के लिए अपलोड रोका गया।`,
      });
    }

    // Verify genuine WebP (RIFF....WEBP) or JPEG (FF D8 FF) magic bytes
    const isWebp =
      buf.length >= 12 &&
      buf[0] === 0x52 &&
      buf[1] === 0x49 &&
      buf[2] === 0x46 &&
      buf[3] === 0x46 &&
      buf[8] === 0x57 &&
      buf[9] === 0x45 &&
      buf[10] === 0x42 &&
      buf[11] === 0x50;
    const isJpeg = buf.length >= 3 && buf[0] === 0xff && buf[1] === 0xd8 && buf[2] === 0xff;
    if (!isWebp && !isJpeg) {
      return res.status(400).json({
        code: 'INVALID_IMAGE_MAGIC',
        error: 'अमान्य फोटो फ़ाइल (WebP/JPEG सत्यापन विफल)।',
      });
    }

    const timestamp = Math.floor(Date.now() / 1000);
    const folder = `gaonrasoi/shops/${shopIdStr}/menu`;
    const publicId = `item_${timestamp}_${crypto.randomBytes(4).toString('hex')}`;
    const signParams = { folder, public_id: publicId, timestamp };
    const signature = signCloudinaryParams(signParams, cfg.apiSecret);

    const formBody = new URLSearchParams({
      file: `data:${mimeType};base64,${cleanB64}`,
      api_key: cfg.apiKey,
      timestamp: String(timestamp),
      folder,
      public_id: publicId,
      signature,
    });

    const cldRes = await fetch(`https://api.cloudinary.com/v1_1/${encodeURIComponent(cfg.cloudName)}/image/upload`, {
      method: 'POST',
      headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
      body: formBody.toString(),
    });
    const cldJson = await cldRes.json().catch(() => ({}));
    if (!cldRes.ok || !cldJson.secure_url) {
      const msg = (cldJson && cldJson.error && cldJson.error.message) || 'Cloudinary upload failed.';
      return res.status(502).json({ error: msg });
    }

    res.json({
      ok: true,
      secure_url: cldJson.secure_url,
      bytes: Number(cldJson.bytes || buf.length),
      verifiedClientBytes: buf.length,
      format: cldJson.format || (isWebp ? 'webp' : 'jpg'),
    });
  } catch (err) {
    console.error('POST /api/admin/media/upload error:', err);
    res.status(500).json({ error: 'फोटो अपलोड सर्वर त्रुटि।' });
  }
});

app.post('/api/admin/media/cleanup-orphan', requireAdmin, async (req, res) => {
  try {
    const imageUrl = String((req.body && req.body.imageUrl) || '').trim();
    if (!imageUrl) return res.json({ cleaned: false });
    await cleanupUnusedCloudinaryImages(imageUrl, req.scopedShopId);
    res.json({ cleaned: true });
  } catch (err) {
    console.error('POST /api/admin/media/cleanup-orphan error:', err);
    res.status(500).json({ error: 'Failed to cleanup orphan image.' });
  }
});

function sanitizeProductVariants(rawVariants, fallbackSelling = 0, fallbackCost = 0) {
  if (!Array.isArray(rawVariants) || rawVariants.length === 0) return { ok: true, variants: [] };
  if (rawVariants.length > 36) {
    return { ok: false, error: 'अधिकतम 36 साइज़/वजन/रंग विकल्प जोड़े जा सकते हैं (Max 36 variants).' };
  }
  const seenIds = new Set();
  const out = [];
  for (let i = 0; i < rawVariants.length; i++) {
    const raw = rawVariants[i];
    if (!raw || typeof raw !== 'object') continue;
    const size = String(raw.size || '').trim().slice(0, 40);
    const color = String(raw.color || '').trim().slice(0, 40);
    const colorHex = /^#[0-9a-fA-F]{3,8}$/.test(String(raw.colorHex || '').trim())
      ? String(raw.colorHex).trim()
      : '';
    let labelHi = String(raw.labelHi || '').trim().slice(0, 80);
    let labelEn = String(raw.labelEn || '').trim().slice(0, 80);
    if (!labelHi) labelHi = [size, color].filter(Boolean).join(' • ');
    if (!labelEn) labelEn = labelHi;
    if (!labelHi) continue;

    let vid = String(raw.vid || '')
      .trim()
      .toLowerCase()
      .replace(/[^a-z0-9_-]+/g, '-')
      .replace(/^-+|-+$/g, '')
      .slice(0, 40);
    if (!vid) {
      vid = `v${i + 1}-${crypto.randomBytes(3).toString('hex')}`;
    }
    if (seenIds.has(vid)) {
      vid = `${vid.slice(0, 32)}-${i + 1}`;
    }
    seenIds.add(vid);

    const sellNum = raw.sellingPrice !== undefined && raw.sellingPrice !== '' ? Number(raw.sellingPrice) : Number(fallbackSelling);
    const costNum = raw.makingCost !== undefined && raw.makingCost !== '' ? Number(raw.makingCost) : Number(fallbackCost);
    const mrpNum = raw.mrpPrice !== undefined && raw.mrpPrice !== '' ? Number(raw.mrpPrice) : 0;
    if (!Number.isFinite(sellNum) || sellNum < 0) {
      return { ok: false, error: `विकल्प "${labelHi}" का बिक्री मूल्य मान्य नहीं है।` };
    }
    if (!Number.isFinite(costNum) || costNum < 0) {
      return { ok: false, error: `विकल्प "${labelHi}" की लागत मान्य नहीं है।` };
    }

    let parsedVarStock = null;
    if (raw.stockCount !== null && raw.stockCount !== undefined && raw.stockCount !== '') {
      const sInt = parseInt(raw.stockCount, 10);
      if (!Number.isInteger(sInt) || sInt < 0) {
        return { ok: false, error: `विकल्प "${labelHi}" का स्टॉक पूर्ण संख्या होना चाहिए।` };
      }
      parsedVarStock = sInt;
    }

    let varImg = '';
    if (raw.imageUrl) {
      const ci = sanitizeMenuImageUrl(raw.imageUrl);
      if (!ci.ok) return { ok: false, error: ci.error };
      varImg = ci.value.slice(0, 600);
    }

    out.push({
      vid,
      labelHi,
      labelEn,
      size,
      color,
      colorHex,
      sellingPrice: Math.max(0, sellNum),
      mrpPrice: Number.isFinite(mrpNum) && mrpNum > 0 ? Math.max(0, mrpNum) : 0,
      makingCost: Math.max(0, costNum),
      inStock: parsedVarStock === 0 ? false : raw.inStock !== undefined ? Boolean(raw.inStock) : true,
      stockCount: parsedVarStock,
      imageUrl: varImg,
    });
  }
  return { ok: true, variants: out };
}

app.post('/api/admin/menu', requireAdmin, async (req, res) => {
  try {
    const {
      nameHi,
      nameEn,
      descHi,
      descEn,
      category,
      unitText,
      warrantyText,
      mrpPrice,
      mrpMode,
      sellingPrice,
      makingCost,
      imageUrl,
      inStock,
      stockCount,
      isVeg,
      dietType,
      variants,
      isPopular,
      sortOrder,
    } = req.body || {};

    if (!nameHi || !nameEn) {
      return res.status(400).json({ error: 'Hindi name and English name are required.' });
    }

    const rawSelling = sellingPrice !== undefined && sellingPrice !== '' ? Number(sellingPrice) : 0;
    const rawCost = makingCost !== undefined && makingCost !== '' ? Number(makingCost) : 0;
    const rawMrp = mrpPrice !== undefined && mrpPrice !== '' ? Number(mrpPrice) : 0;
    const normalizedMrpMode = mrpMode === 'MRP' || mrpMode === 'NO_MRP' ? mrpMode : null;
    if (normalizedMrpMode === 'MRP' && (!Number.isFinite(rawMrp) || rawMrp <= 0)) return res.status(400).json({ error: 'MRP मोड में वैध MRP मूल्य आवश्यक है।' });
    if (normalizedMrpMode !== 'MRP' && mrpMode !== undefined && mrpMode !== null && mrpMode !== '' && !['MRP', 'NO_MRP'].includes(mrpMode)) return res.status(400).json({ error: 'Invalid mrpMode.' });
    if (!Number.isFinite(rawSelling) || rawSelling < 0 || !Number.isFinite(rawCost) || rawCost < 0) {
      return res.status(400).json({ error: 'Valid non-negative numbers are required for selling price and cost.' });
    }

    const varCheck = sanitizeProductVariants(variants, rawSelling, rawCost);
    if (!varCheck.ok) {
      return res.status(400).json({ error: varCheck.error });
    }
    const cleanVariants = normalizedMrpMode === 'MRP' ? varCheck.variants : varCheck.variants.map((v) => ({ ...v, mrpPrice: 0 }));
    if (cleanVariants.length === 0 && (sellingPrice === undefined || sellingPrice === '')) {
      return res.status(400).json({ error: 'Selling price is required.' });
    }

    // If product has variants, base sellingPrice/makingCost reflect the lowest-priced variant for fair card display!
    let effectiveSelling = Math.max(0, rawSelling);
    let effectiveCost = Math.max(0, rawCost);
    let effectiveMrp = Number.isFinite(rawMrp) && rawMrp > 0 ? Math.max(0, rawMrp) : 0;
    if (cleanVariants.length > 0) {
      const sortedByPrice = [...cleanVariants].sort((a, b) => a.sellingPrice - b.sellingPrice);
      effectiveSelling = sortedByPrice[0].sellingPrice;
      effectiveCost = sortedByPrice[0].makingCost;
      if (sortedByPrice[0].mrpPrice > 0) effectiveMrp = sortedByPrice[0].mrpPrice;
    }

    let parsedStock = null;
    if (stockCount !== null && stockCount !== undefined && stockCount !== '') {
      const sInt = parseInt(stockCount, 10);
      if (!Number.isInteger(sInt) || sInt < 0) {
        return res.status(400).json({ error: 'Stock count must be a non-negative integer.' });
      }
      parsedStock = sInt;
    }

    const cleanImage = sanitizeMenuImageUrl(imageUrl);
    if (!cleanImage.ok) {
      return res.status(400).json({ error: cleanImage.error });
    }

    const shopTypeNorm = normalizeShopType(req.scopedShop && req.scopedShop.shopType);
    const cleanCategory = normalizeMainCategory(category, shopTypeNorm);
    const defaultSort = DEFAULT_CATEGORY_SORT_ORDER[cleanCategory] || 100;
    const shopDefaultDiet = defaultDietTypeForShop(shopTypeNorm);
    const rawDiet = DIET_TYPE_ENUM.includes(String(dietType || '').toUpperCase())
      ? String(dietType).toUpperCase()
      : isVeg === false
      ? 'NON_VEG'
      : shopDefaultDiet;
    const dietChecked = normalizePublicItemDiet(
      { nameHi, nameEn, dietType: rawDiet, isVeg: rawDiet !== 'NON_VEG' && rawDiet !== 'EGG' },
      cleanCategory,
      shopTypeNorm
    );
    const resolvedDiet = dietChecked.dietType;

    const anyVariantAvail =
      cleanVariants.length > 0
        ? cleanVariants.some((v) => v.inStock !== false && (v.stockCount === null || v.stockCount > 0))
        : true;

    const item = await MenuItem.create({
      shopId: req.scopedShopId,
      nameHi: String(nameHi).trim(),
      nameEn: String(nameEn).trim(),
      descHi: descHi ? String(descHi).trim() : '',
      descEn: descEn ? String(descEn).trim() : '',
      category: cleanCategory,
      unitText: unitText ? String(unitText).trim().slice(0, 40) : '',
      warrantyText: warrantyText ? String(warrantyText).trim().slice(0, 60) : '',
      mrpPrice: normalizedMrpMode === 'MRP' ? effectiveMrp : 0,
      mrpMode: normalizedMrpMode,
      sellingPrice: effectiveSelling,
      makingCost: effectiveCost,
      imageUrl: cleanImage.value,
      inStock: cleanVariants.length > 0 ? anyVariantAvail && (inStock !== false) : parsedStock === 0 ? false : inStock !== undefined ? Boolean(inStock) : true,
      stockCount: cleanVariants.length > 0 ? null : parsedStock,
      isVeg: resolvedDiet !== 'NON_VEG' && resolvedDiet !== 'EGG',
      dietType: resolvedDiet,
      variants: cleanVariants,
      isPopular: isPopular !== undefined ? Boolean(isPopular) : false,
      sortOrder:
        sortOrder !== undefined && sortOrder !== null && sortOrder !== '' && Number.isFinite(Number(sortOrder))
          ? Number(sortOrder)
          : defaultSort,
    });

    invalidatePublicReadCache(req.scopedShopId);
    res.status(201).json({ item });
  } catch (err) {
    console.error('POST /api/admin/menu error:', err);
    res.status(500).json({ error: 'Failed to create menu item.' });
  }
});

app.put('/api/admin/menu/:id', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const updates = {};
    const {
      nameHi,
      nameEn,
      descHi,
      descEn,
      category,
      unitText,
      warrantyText,
      mrpPrice,
      mrpMode,
      sellingPrice,
      makingCost,
      imageUrl,
      inStock,
      stockCount,
      isVeg,
      dietType,
      variants,
      isPopular,
      sortOrder,
    } = req.body || {};

    if (nameHi !== undefined) {
      updates.nameHi = String(nameHi).trim();
      if (!updates.nameHi) return res.status(400).json({ error: 'Item name cannot be empty.' });
    }
    if (nameEn !== undefined) {
      updates.nameEn = String(nameEn).trim();
      if (!updates.nameEn) return res.status(400).json({ error: 'Item English name cannot be empty.' });
    }
    if (descHi !== undefined) updates.descHi = String(descHi).trim();
    if (descEn !== undefined) updates.descEn = String(descEn).trim();
    if (category !== undefined) {
      const shopTypeNorm = normalizeShopType(req.scopedShop && req.scopedShop.shopType);
      updates.category = normalizeMainCategory(category, shopTypeNorm);
      if (!updates.category) return res.status(400).json({ error: 'Category cannot be empty.' });
    }
    if (unitText !== undefined) updates.unitText = String(unitText || '').trim().slice(0, 40);
    if (warrantyText !== undefined) updates.warrantyText = String(warrantyText || '').trim().slice(0, 60);
    if (mrpMode !== undefined) {
      if (mrpMode !== null && mrpMode !== '' && !['MRP', 'NO_MRP'].includes(mrpMode)) return res.status(400).json({ error: 'Invalid mrpMode.' });
      updates.mrpMode = mrpMode === 'MRP' || mrpMode === 'NO_MRP' ? mrpMode : null;
    }
    if (mrpPrice !== undefined) {
      const m = mrpPrice === '' || mrpPrice === null ? 0 : Number(mrpPrice);
      if (!Number.isFinite(m) || m < 0) return res.status(400).json({ error: 'Invalid mrpPrice.' });
      updates.mrpPrice = m;
    }
    if (updates.mrpMode === 'MRP' && !((updates.mrpPrice ?? Number(req.body?.mrpPrice)) > 0)) return res.status(400).json({ error: 'MRP मोड में वैध MRP मूल्य आवश्यक है।' });
    if (updates.mrpMode === 'NO_MRP') {
      updates.mrpPrice = 0;
      if (Array.isArray(variants)) updates.variants = variants.map((v) => ({ ...v, mrpPrice: 0 }));
      else {
        const existingMrpVariants = await MenuItem.findOne({ _id: req.params.id, shopId: req.scopedShopId }).select('variants').lean();
        if (!existingMrpVariants) return res.status(404).json({ error: 'Menu item not found.' });
        updates.variants = (existingMrpVariants.variants || []).map((v) => ({ ...v, mrpPrice: 0 }));
      }
    }
    if (sellingPrice !== undefined) {
      const n = Number(sellingPrice);
      if (!Number.isFinite(n) || n < 0) return res.status(400).json({ error: 'Invalid sellingPrice.' });
      updates.sellingPrice = n;
    }
    if (makingCost !== undefined) {
      const n = Number(makingCost);
      if (!Number.isFinite(n) || n < 0) return res.status(400).json({ error: 'Invalid makingCost.' });
      updates.makingCost = n;
    }
    if (imageUrl !== undefined) {
      const cleanImage = sanitizeMenuImageUrl(imageUrl);
      if (!cleanImage.ok) return res.status(400).json({ error: cleanImage.error });
      updates.imageUrl = cleanImage.value;
    }
    if (inStock !== undefined) updates.inStock = Boolean(inStock);
    if (stockCount !== undefined) {
      if (stockCount === null || stockCount === '') {
        updates.stockCount = null;
      } else {
        const sInt = parseInt(stockCount, 10);
        if (!Number.isInteger(sInt) || sInt < 0) return res.status(400).json({ error: 'Invalid stockCount.' });
        updates.stockCount = sInt;
      }
    }
    if (dietType !== undefined && DIET_TYPE_ENUM.includes(String(dietType).toUpperCase())) {
      const dt = String(dietType).toUpperCase();
      updates.dietType = dt;
      updates.isVeg = dt !== 'NON_VEG' && dt !== 'EGG';
    } else if (isVeg !== undefined) {
      updates.isVeg = Boolean(isVeg);
      if (Boolean(isVeg) === false) updates.dietType = 'NON_VEG';
      else if ((req.scopedShop && normalizeShopType(req.scopedShop.shopType)) === 'FOOD_BAKERY') updates.dietType = 'VEG';
    }
    if (variants !== undefined) {
      const existingVariantPricing = await MenuItem.findOne({ _id: req.params.id, shopId: req.scopedShopId })
        .select('sellingPrice makingCost')
        .lean();
      if (!existingVariantPricing) return res.status(404).json({ error: 'Menu item not found.' });
      const varCheck = sanitizeProductVariants(
        updates.mrpMode === 'NO_MRP' ? variants.map((v) => ({ ...v, mrpPrice: 0 })) : variants,
        updates.sellingPrice !== undefined ? updates.sellingPrice : existingVariantPricing.sellingPrice,
        updates.makingCost !== undefined ? updates.makingCost : existingVariantPricing.makingCost
      );
      if (!varCheck.ok) return res.status(400).json({ error: varCheck.error });
      updates.variants = varCheck.variants;
      if (varCheck.variants.length > 0) {
        const sortedByPrice = [...varCheck.variants].sort((a, b) => a.sellingPrice - b.sellingPrice);
        updates.sellingPrice = sortedByPrice[0].sellingPrice;
        updates.makingCost = sortedByPrice[0].makingCost;
        if (sortedByPrice[0].mrpPrice > 0) updates.mrpPrice = sortedByPrice[0].mrpPrice;
        updates.stockCount = null;
        const anyAvail = varCheck.variants.some((v) => v.inStock !== false && (v.stockCount === null || v.stockCount > 0));
        if (!anyAvail) updates.inStock = false;
        else if (inStock === undefined) updates.inStock = true;
      }
    }
    if (isPopular !== undefined) updates.isPopular = Boolean(isPopular);
    if (sortOrder !== undefined && Number.isFinite(Number(sortOrder))) updates.sortOrder = Number(sortOrder);

    let existingItem = null;
    if (
      updates.imageUrl !== undefined ||
      updates.variants !== undefined ||
      (updates.inStock === true && stockCount === undefined && updates.stockCount !== 0) ||
      (inStock === undefined && Number.isInteger(updates.stockCount) && updates.stockCount > 0)
    ) {
      existingItem = await MenuItem.findOne({ _id: req.params.id, shopId: req.scopedShopId })
        .select('imageUrl stockCount variants')
        .lean();
      if (!existingItem) return res.status(404).json({ error: 'Menu item not found.' });
    }

    if (updates.stockCount === 0) {
      updates.inStock = false;
    } else if (inStock === undefined && Number.isInteger(updates.stockCount) && updates.stockCount > 0) {
      if (existingItem && existingItem.stockCount === 0) updates.inStock = true;
    } else if (updates.inStock === true && stockCount === undefined) {
      if (existingItem && existingItem.stockCount === 0) {
        updates.stockCount = null;
      }
    }

    const item = await MenuItem.findOneAndUpdate(
      { _id: req.params.id, shopId: req.scopedShopId },
      updates,
      { returnDocument: 'after' }
    ).lean();
    if (!item) return res.status(404).json({ error: 'Menu item not found.' });

    if (existingItem && (updates.imageUrl !== undefined || updates.variants !== undefined)) {
      const prevCombined = [
        existingItem.imageUrl || '',
        ...((existingItem.variants || []).map((v) => v.imageUrl || '')),
      ]
        .filter(Boolean)
        .join(' + ');
      const nextCombined = [item.imageUrl || '', ...((item.variants || []).map((v) => v.imageUrl || ''))]
        .filter(Boolean)
        .join(' + ');
      if (prevCombined && prevCombined !== nextCombined) {
        const cfg = getCloudinaryConfig();
        if (cfg.configured) {
          const oldIds = extractOwnedCloudinaryPublicIds(prevCombined, cfg.cloudName, req.scopedShopId);
          const newIds = new Set(extractOwnedCloudinaryPublicIds(nextCombined, cfg.cloudName, req.scopedShopId));
          const removed = oldIds.filter((pid) => !newIds.has(pid));
          if (removed.length > 0) {
            setImmediate(() => {
              cleanupUnusedCloudinaryImages(prevCombined, req.scopedShopId);
            });
          }
        }
      }
    }

    invalidatePublicReadCache(req.scopedShopId);
    res.json({ item });
  } catch (err) {
    console.error('PUT /api/admin/menu/:id error:', err);
    res.status(500).json({ error: 'Failed to update menu item.' });
  }
});

app.delete('/api/admin/menu/:id', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const deleted = await MenuItem.findOneAndDelete({ _id: req.params.id, shopId: req.scopedShopId }).lean();
    if (!deleted) return res.status(404).json({ error: 'Menu item not found.' });
    const allImgs = [deleted.imageUrl || '', ...((deleted.variants || []).map((v) => v.imageUrl || ''))]
      .filter(Boolean)
      .join(' + ');
    if (allImgs) {
      setImmediate(() => {
        cleanupUnusedCloudinaryImages(allImgs, req.scopedShopId);
      });
    }
    invalidatePublicReadCache(req.scopedShopId);
    res.json({ deletedId: req.params.id });
  } catch (err) {
    console.error('DELETE /api/admin/menu/:id error:', err);
    res.status(500).json({ error: 'Failed to delete menu item.' });
  }
});


// --- PRIVATE MASTER CATALOG SYNC (makingCost stays strictly on private backend) ---
const CLEAN_MENU_CATALOG = [
  {
    "nameHi": "गरमा-गरम समोसा",
    "nameEn": "Samosa",
    "legacyEn": [
      "Samosa"
    ],
    "descHi": "तीखी हरी और मीठी इमली चटनी के साथ (1 पीस)",
    "descEn": "Crispy potato-stuffed samosa with green & tamarind chutney (1 pc)",
    "category": "Snacks",
    "sellingPrice": 22,
    "makingCost": 15,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 1
  },
  {
    "nameHi": "पैटीज़",
    "nameEn": "Patties",
    "legacyEn": [
      "Patties",
      "Aloo Patties"
    ],
    "descHi": "खस्ता बेक्ड पफ पेस्ट्री चटपटे मसाले के साथ (1 पीस)",
    "descEn": "Flaky golden puff pastry filled with spiced masala (1 pc)",
    "category": "Snacks",
    "sellingPrice": 32,
    "makingCost": 25,
    "imageUrl": "https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 2
  },
  {
    "nameHi": "ब्रेड पकौड़ा",
    "nameEn": "Bread Pakora",
    "legacyEn": [
      "Bread Pakora"
    ],
    "descHi": "मसाला आलू स्टफिंग वाला गरमा-गरम कुरकुरा ब्रेड पकौड़ा",
    "descEn": "Golden gram-flour battered bread stuffed with spiced potato",
    "category": "Snacks",
    "sellingPrice": 30,
    "makingCost": 25,
    "imageUrl": "https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 3
  },
  {
    "nameHi": "वेज बर्गर",
    "nameEn": "Veg Burger",
    "legacyEn": [
      "Veg Burger",
      "Burger",
      "Desi Masala Burger"
    ],
    "descHi": "क्रिस्पी आलू टिक्की, प्याज़, टमाटर और स्पेशल सॉस",
    "descEn": "Crispy aloo tikki patty, fresh veggies & tangy house sauce",
    "category": "Fast Food",
    "sellingPrice": 32,
    "makingCost": 25,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 4
  },
  {
    "nameHi": "वेज चाउमीन (छोटी प्लेट)",
    "nameEn": "Veg Chowmein (Small)",
    "legacyEn": [
      "Veg Chowmein (Small)"
    ],
    "descHi": "हल्की भूख के लिए गर्मागर्म देसी वेज चाउमीन (छोटी प्लेट)",
    "descEn": "Hot street-style veg noodles in small single-serve portion",
    "category": "Chinese",
    "sellingPrice": 25,
    "makingCost": 20,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 5
  },
  {
    "nameHi": "वेज चाउमीन (मीडियम प्लेट)",
    "nameEn": "Veg Chowmein (Medium)",
    "legacyEn": [
      "Veg Chowmein (Medium)",
      "Veg Chowmein",
      "Veg Chowmein (Regular)"
    ],
    "descHi": "ताज़ी सब्ज़ियों और देसी मसालों के साथ मीडियम प्लेट",
    "descEn": "Street-style stir-fried noodles tossed with crunchy veggies (Medium)",
    "category": "Chinese",
    "sellingPrice": 35,
    "makingCost": 30,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 6
  },
  {
    "nameHi": "वेज चाउमीन (फुल बड़ी प्लेट)",
    "nameEn": "Veg Chowmein (Large)",
    "legacyEn": [
      "Veg Chowmein (Large)"
    ],
    "descHi": "2 लोगों के लिए भरपूर मसालेदार वेज चाउमीन फुल बड़ी प्लेट",
    "descEn": "Generous full large plate of spicy street-style veg chowmein",
    "category": "Chinese",
    "sellingPrice": 60,
    "makingCost": 50,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 7
  },
  {
    "nameHi": "एग चाउमीन (लार्ज)",
    "nameEn": "Egg Chowmein (Large)",
    "legacyEn": [
      "Egg Chowmein (Large)",
      "Egg Chowmein"
    ],
    "descHi": "डबल अंडे और स्पाइसी सॉस के साथ गरम फुल लार्ज चाउमीन",
    "descEn": "Large wok-tossed noodles with double scrambled egg & chili sauce",
    "category": "Chinese",
    "sellingPrice": 60,
    "makingCost": 50,
    "imageUrl": "https://www.easycookingwithmolly.com/wp-content/uploads/2023/04/indian-style-egg-chow-mein-recipe.jpg",
    "inStock": true,
    "isVeg": false,
    "isPopular": false,
    "sortOrder": 8
  },
  {
    "nameHi": "वेज मोमोज़ (4 पीस)",
    "nameEn": "Veg Momos (4 Pcs)",
    "legacyEn": [
      "Veg Momos (4 Pcs)",
      "Momos (4 Pcs)"
    ],
    "descHi": "तीखी लाल मोमो चटनी के साथ 4 स्टीम्ड मोमोज़",
    "descEn": "4 hot steamed veg dumplings served with spicy red garlic chutney",
    "category": "Chinese",
    "sellingPrice": 25,
    "makingCost": 20,
    "imageUrl": "https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 9
  },
  {
    "nameHi": "वेज मोमोज़ (10 पीस)",
    "nameEn": "Veg Momos (10 Pcs)",
    "legacyEn": [
      "Momos",
      "Veg Momos (10 Pcs)"
    ],
    "descHi": "तीखी लाल मोमो चटनी के साथ 10 गरम स्टीम्ड मोमोज़",
    "descEn": "10 steamed veg dumplings served with fiery red garlic chutney",
    "category": "Chinese",
    "sellingPrice": 57,
    "makingCost": 40,
    "imageUrl": "https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 10
  },
  {
    "nameHi": "कचौड़ी सब्ज़ी (2 पीस)",
    "nameEn": "Kachori Sabzi",
    "legacyEn": [
      "Kachori Sabzi"
    ],
    "descHi": "2 खस्ता कचौड़ी और चटपटी आलू रसेदार सब्ज़ी",
    "descEn": "2 crispy dal kachoris paired with spicy homestyle aloo sabzi",
    "category": "Meals",
    "sellingPrice": 22,
    "makingCost": 15,
    "imageUrl": "https://media.istockphoto.com/id/2235590451/photo/traditional-indian-kachori-with-aloo-sabzi-and-chole.jpg?s=612x612&w=0&k=20&c=Yc4eJZiX_Ye7A35TzgDi8LgCerOT2kSSnkg2pS1CSJM=",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 11
  },
  {
    "nameHi": "2 समोसा + पेप्सी (400 ml बोतल)",
    "nameEn": "2 Samosa + Pepsi (400 ml)",
    "legacyEn": [
      "2 Samosa + Pepsi (400 ml)",
      "2 Samosa + Pepsi/Campa (400 ml Bottle)",
      "2 Samosa + 1 Campa Cola (Plastic Bottle)"
    ],
    "descHi": "2 गरमा-गरम समोसा चटनी के साथ + 1 चिल्ड पेप्सी 400 ml प्लास्टिक बोतल (₹2 बचत)।",
    "descEn": "2 hot samosas with chutney + 1 chilled Pepsi 400 ml PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 62,
    "makingCost": 47,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 12
  },
  {
    "nameHi": "2 समोसा + माउंटेन ड्यू (400 ml बोतल)",
    "nameEn": "2 Samosa + Mountain Dew (400 ml)",
    "legacyEn": [
      "2 Samosa + Mountain Dew (400 ml)",
      "2 Samosa + Mountain Dew (400 ml Bottle)"
    ],
    "descHi": "2 गरमा-गरम समोसा चटनी के साथ + 1 ठंडी 400 ml माउंटेन ड्यू प्लास्टिक बोतल (₹2 बचत)।",
    "descEn": "2 hot samosas with chutney + 1 chilled 400 ml Mountain Dew PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 62,
    "makingCost": 47,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1000-1000,pr-true,f-auto,q-40,dpr-2/cms/product_variant/fefaf768-d602-49ef-aa9d-28ea8e917336/Mountain-Dew-Soft-Drink-PET-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 13
  },
  {
    "nameHi": "2 पैटीज़ + कैंपा कोला (500 ml)",
    "nameEn": "2 Patties + Campa Cola (500 ml)",
    "legacyEn": [
      "2 Patties + Campa Cola (500 ml)",
      "2 Aloo Patties + Campa Cola (500 ml)",
      "2 Aloo Patties + Campa/Pepsi (400 ml Bottle)",
      "2 Aloo Patties +1 Campa Cola (Plastic Bottle)"
    ],
    "descHi": "2 खस्ता मसाला पैटीज़ + 1 चिल्ड कैंपा कोला 500 ml प्लास्टिक बोतल (₹2 बचत)।",
    "descEn": "2 flaky masala patties + 1 chilled Campa Cola 500 ml PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 82,
    "makingCost": 66,
    "imageUrl": "https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10 + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 14
  },
  {
    "nameHi": "2 ब्रेड पकौड़ा + पेप्सी (400 ml बोतल)",
    "nameEn": "2 Bread Pakora + Pepsi (400 ml)",
    "legacyEn": [
      "2 Bread Pakora + Pepsi (400 ml)"
    ],
    "descHi": "2 गरमा-गरम मसाला आलू ब्रेड पकौड़ा + 1 चिल्ड 400 ml पेप्सी बोतल।",
    "descEn": "2 hot stuffed bread pakoras + 1 chilled 400 ml Pepsi PET bottle.",
    "category": "Combos",
    "sellingPrice": 80,
    "makingCost": 67,
    "imageUrl": "https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 15
  },
  {
    "nameHi": "वेज बर्गर + माउंटेन ड्यू (400 ml बोतल)",
    "nameEn": "Veg Burger + Mountain Dew (400 ml)",
    "legacyEn": [
      "Veg Burger + Mountain Dew (400 ml)",
      "Desi Burger + Mountain Dew (400 ml)"
    ],
    "descHi": "1 क्रिस्पी मसाला आलू टिक्की वेज बर्गर + 1 ठंडी 400 ml माउंटेन ड्यू बोतल।",
    "descEn": "1 crispy aloo tikki veg burger + 1 chilled 400 ml Mountain Dew bottle.",
    "category": "Combos",
    "sellingPrice": 52,
    "makingCost": 42,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1000-1000,pr-true,f-auto,q-40,dpr-2/cms/product_variant/fefaf768-d602-49ef-aa9d-28ea8e917336/Mountain-Dew-Soft-Drink-PET-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 16
  },
  {
    "nameHi": "कचौड़ी सब्ज़ी + 1 समोसा + पेप्सी (400 ml)",
    "nameEn": "Kachori Sabzi + Samosa + Pepsi (400 ml)",
    "legacyEn": [
      "Kachori Sabzi + Samosa + Pepsi (400 ml)"
    ],
    "descHi": "2 खस्ता कचौड़ी रसेदार आलू सब्ज़ी + 1 गरम समोसा + 1 चिल्ड पेप्सी 400 ml (₹2 बचत)।",
    "descEn": "2 crispy kachori sabzi + 1 hot samosa + 1 chilled Pepsi 400 ml bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 62,
    "makingCost": 47,
    "imageUrl": "https://media.istockphoto.com/id/2235590451/photo/traditional-indian-kachori-with-aloo-sabzi-and-chole.jpg?s=612x612&w=0&k=20&c=Yc4eJZiX_Ye7A35TzgDi8LgCerOT2kSSnkg2pS1CSJM= + https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 17
  },
  {
    "nameHi": "वेज चाउमीन (मीडियम) + माउंटेन ड्यू (400 ml)",
    "nameEn": "Veg Chowmein + Mountain Dew (400 ml)",
    "legacyEn": [
      "Veg Chowmein + Mountain Dew (400 ml)"
    ],
    "descHi": "1 मीडियम प्लेट मसालेदार वेज चाउमीन + 1 चिल्ड 400 ml माउंटेन ड्यू।",
    "descEn": "1 medium plate spicy veg chowmein + 1 chilled 400 ml Mountain Dew.",
    "category": "Combos",
    "sellingPrice": 55,
    "makingCost": 47,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1000-1000,pr-true,f-auto,q-40,dpr-2/cms/product_variant/fefaf768-d602-49ef-aa9d-28ea8e917336/Mountain-Dew-Soft-Drink-PET-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 18
  },
  {
    "nameHi": "एग चाउमीन (लार्ज) + पेप्सी (400 ml बोतल)",
    "nameEn": "Egg Chowmein + Pepsi (400 ml)",
    "legacyEn": [
      "Egg Chowmein + Pepsi (400 ml)"
    ],
    "descHi": "डबल अंडे वाली गरम लार्ज एग चाउमीन + 1 ठंडी 400 ml पेप्सी प्लास्टिक बोतल (₹2 बचत)।",
    "descEn": "Hot double-egg large chowmein + 1 chilled 400 ml Pepsi PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 78,
    "makingCost": 67,
    "imageUrl": "https://www.easycookingwithmolly.com/wp-content/uploads/2023/04/indian-style-egg-chow-mein-recipe.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": false,
    "isPopular": false,
    "sortOrder": 19
  },
  {
    "nameHi": "छोटी चाउमीन + 4 मोमोज़ + माउंटेन ड्यू (400 ml)",
    "nameEn": "Small Chowmein + 4 Momos + Dew (400 ml)",
    "legacyEn": [
      "Small Chowmein + 4 Momos + Dew (400 ml)"
    ],
    "descHi": "देसी वेज चाउमीन (छोटी प्लेट) + 4 वेज मोमोज़ लाल चटनी + 400 ml माउंटेन ड्यू (₹2 बचत)।",
    "descEn": "Small veg chowmein + 4 steamed veg momos with chutney + 400 ml Dew (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 68,
    "makingCost": 57,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1000-1000,pr-true,f-auto,q-40,dpr-2/cms/product_variant/fefaf768-d602-49ef-aa9d-28ea8e917336/Mountain-Dew-Soft-Drink-PET-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 20
  },
  {
    "nameHi": "वेज मोमोज़ (10 पीस) + कैंपा गोल्ड कैन (185 ml)",
    "nameEn": "10 Veg Momos + Campa Gold Can (185 ml)",
    "legacyEn": [
      "10 Veg Momos + Campa Gold Can (185 ml)"
    ],
    "descHi": "10 स्टीम्ड वेज मोमोज़ तीखी लाल चटनी के साथ + 1 चिल्ड कैंपा गोल्ड बूस्ट कैन (₹3 बचत)।",
    "descEn": "10 steamed veg momos with fiery chutney + 1 chilled Campa Gold Boost can (Save ₹3).",
    "category": "Combos",
    "sellingPrice": 84,
    "makingCost": 64,
    "imageUrl": "https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/4c3e00f1-91d0-460a-ac49-ae5fb29cc823/Campa-Gold-Boost-Energy-Drink.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 21
  },
  {
    "nameHi": "वेज बर्गर + 4 मोमोज़ + HELL एनर्जी कैन (250 ml)",
    "nameEn": "Burger + 4 Momos + HELL Can (250 ml)",
    "legacyEn": [
      "Burger + 4 Momos + HELL Can (250 ml)"
    ],
    "descHi": "1 क्रिस्पी वेज बर्गर + 4 स्टीम्ड वेज मोमोज़ + 1 चिल्ड HELL एनर्जी ड्रिंक कैन (₹3 बचत)।",
    "descEn": "1 crispy veg burger + 4 steamed veg momos + 1 chilled HELL 250 ml can (Save ₹3).",
    "category": "Combos",
    "sellingPrice": 114,
    "makingCost": 94,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-1085-1085,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9a193d32-4814-4cfe-adf8-8e05fc4fed67/HELL-Energy-Drink-Classic-Canned-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 22
  },
  {
    "nameHi": "फैमिली पैक: 4 समोसा + 2 कचौड़ी + 1.25L ड्यू",
    "nameEn": "Family Pack: 4 Samosa + 2 Kachori + 1.25L Dew",
    "legacyEn": [
      "Family Pack: 4 Samosa + 2 Kachori + 1.25L Dew"
    ],
    "descHi": "4 गरम समोसा + 2 प्लेट कचौड़ी सब्ज़ी + 1 बड़ी 1.25 Litre माउंटेन ड्यू बोतल (₹8 बचत)।",
    "descEn": "4 hot samosas + 2 plates kachori sabzi + 1 family 1.25 L Mountain Dew PET (Save ₹8).",
    "category": "Combos",
    "sellingPrice": 179,
    "makingCost": 137,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://media.istockphoto.com/id/2235590451/photo/traditional-indian-kachori-with-aloo-sabzi-and-chole.jpg?s=612x612&w=0&k=20&c=Yc4eJZiX_Ye7A35TzgDi8LgCerOT2kSSnkg2pS1CSJM= + https://fetchnbuy.in/cdn/shop/products/61b6jrE4fAL._SL1500_ce2895fc-6734-4ea9-a065-e5a70b6fc7fc_grande.jpg?v=1662545035",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 23
  },
  {
    "nameHi": "पेप्सी (400 ml प्लास्टिक बोतल)",
    "nameEn": "Pepsi (400 ml Plastic Bottle)",
    "legacyEn": [
      "Pepsi (400 ml Plastic Bottle)",
      "Pepsi (250 ml / 400 ml Plastic Bottle)"
    ],
    "descHi": "बर्फ जैसी ठंडी 400 ml पेप्सी सील्ड प्लास्टिक बोतल — ₹20 MRP पर।",
    "descEn": "Chilled 400 ml Pepsi sealed plastic bottle at ₹20 MRP.",
    "category": "Cold Drinks",
    "sellingPrice": 20,
    "makingCost": 17,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 24
  },
  {
    "nameHi": "माउंटेन ड्यू (400 ml प्लास्टिक बोतल)",
    "nameEn": "Mountain Dew (400 ml Plastic Bottle)",
    "legacyEn": [
      "Mountain Dew (400 ml Plastic Bottle)",
      "Mountain Dew (250+150 ml Plastic Bottle)"
    ],
    "descHi": "बर्फ जैसी ठंडी 400 ml माउंटेन ड्यू सील्ड प्लास्टिक बोतल मात्र ₹20 में।",
    "descEn": "Chilled 400 ml Mountain Dew sealed PET bottle at ₹20 MRP.",
    "category": "Cold Drinks",
    "sellingPrice": 20,
    "makingCost": 17,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1000-1000,pr-true,f-auto,q-40,dpr-2/cms/product_variant/fefaf768-d602-49ef-aa9d-28ea8e917336/Mountain-Dew-Soft-Drink-PET-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 25
  },
  {
    "nameHi": "कैंपा कोला (500 ml प्लास्टिक बोतल)",
    "nameEn": "Campa Cola (500 ml Plastic Bottle)",
    "legacyEn": [
      "Campa Cola (500 ml Plastic Bottle)"
    ],
    "descHi": "एकदम ठंडी चिल्ड कैंपा कोला 500 ml सील्ड प्लास्टिक बोतल मात्र ₹20 में।",
    "descEn": "Chilled 500 ml Campa Cola sealed plastic bottle at ₹20 MRP.",
    "category": "Cold Drinks",
    "sellingPrice": 20,
    "makingCost": 16,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 26
  },
  {
    "nameHi": "कैंपा ऑरेंज (500 ml प्लास्टिक बोतल)",
    "nameEn": "Campa Orange (500 ml Plastic Bottle)",
    "legacyEn": [
      "Campa Orange (500 ml Plastic Bottle)"
    ],
    "descHi": "चिल्ड 500 ml कैंपा ऑरेंज प्लास्टिक बोतल मात्र ₹20 में। खट्टा-मीठा ताज़ा संतरा स्वाद।",
    "descEn": "Chilled 500 ml Campa Orange sealed plastic bottle with tangy orange flavor.",
    "category": "Cold Drinks",
    "sellingPrice": 20,
    "makingCost": 16,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/885e60d8-f76f-4e69-ace7-909fe6d49618/Campa-Orange-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 27
  },
  {
    "nameHi": "पेप्सी बड़ी बोतल (1 Litre प्लास्टिक)",
    "nameEn": "Pepsi Big Bottle (1 Litre PET)",
    "legacyEn": [
      "Pepsi Big Bottle (1 Litre PET)"
    ],
    "descHi": "चिल्ड 1 लीटर पेप्सी की बड़ी प्लास्टिक बोतल — परिवार व दोस्तों के लिए बेस्ट।",
    "descEn": "Chilled 1 Litre Pepsi big PET bottle — ideal for family & group snacks.",
    "category": "Cold Drinks",
    "sellingPrice": 55,
    "makingCost": 46,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-1500-1500,pr-true,f-auto,q-40,dpr-2/cms/product_variant/a154ec68-0d3a-4f46-b845-8d5a3bea11e1/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 28
  },
  {
    "nameHi": "माउंटेन ड्यू बड़ी बोतल (1.25 Litre प्लास्टिक)",
    "nameEn": "Mountain Dew Family Bottle (1.25 L PET)",
    "legacyEn": [
      "Mountain Dew Family Bottle (1.25 L PET)"
    ],
    "descHi": "बर्फ जैसी ठंडी 1.25 लीटर माउंटेन ड्यू बड़ी प्लास्टिक बोतल — पार्टी पैक।",
    "descEn": "Chilled 1.25 Litre Mountain Dew family plastic bottle for group sharing.",
    "category": "Cold Drinks",
    "sellingPrice": 55,
    "makingCost": 47,
    "imageUrl": "https://fetchnbuy.in/cdn/shop/products/61b6jrE4fAL._SL1500_ce2895fc-6734-4ea9-a065-e5a70b6fc7fc_grande.jpg?v=1662545035",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 29
  },
  {
    "nameHi": "कैंपा गोल्ड बूस्ट कैन (185 ml)",
    "nameEn": "Campa Gold Boost Can (185 ml)",
    "legacyEn": [
      "Campa Gold Boost Can (185 ml)"
    ],
    "descHi": "तुरंत ताज़गी और एनर्जी देने वाली ठंडी कैंपा गोल्ड बूस्ट कैन 185 ml मात्र ₹30 MRP में।",
    "descEn": "Chilled 185 ml Campa Gold Boost energy drink tin can at ₹30 MRP.",
    "category": "Beverages",
    "sellingPrice": 30,
    "makingCost": 24,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/4c3e00f1-91d0-460a-ac49-ae5fb29cc823/Campa-Gold-Boost-Energy-Drink.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 30
  },
  {
    "nameHi": "HELL एनर्जी ड्रिंक क्लासिक (250 ml कैन)",
    "nameEn": "HELL Classic Energy Drink (250 ml Can)",
    "legacyEn": [
      "HELL Classic Energy Drink (250 ml Can)"
    ],
    "descHi": "चिल्ड 250 ml HELL एनर्जी ड्रिंक कैन मात्र ₹60 MRP में।",
    "descEn": "Chilled 250 ml HELL Classic energy drink tin can at ₹60 MRP.",
    "category": "Beverages",
    "sellingPrice": 60,
    "makingCost": 49,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-1085-1085,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9a193d32-4814-4cfe-adf8-8e05fc4fed67/HELL-Energy-Drink-Classic-Canned-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 31
  },
  {
    "nameHi": "रेड बुल एनर्जी ड्रिंक (250 ml कैन)",
    "nameEn": "Red Bull Energy Drink (250 ml Can)",
    "legacyEn": [
      "Red Bull Energy Drink (250 ml Can)"
    ],
    "descHi": "ओरिजिनल चिल्ड 250 ml रेड बुल एनर्जी ड्रिंक कैन ₹125 MRP में।",
    "descEn": "Original chilled 250 ml Red Bull energy drink can at ₹125 MRP.",
    "category": "Beverages",
    "sellingPrice": 125,
    "makingCost": 108,
    "imageUrl": "https://m.media-amazon.com/images/I/41B81mP+y9L.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 32
  },
  {
    "nameHi": "समोसा पैक (3 पीस)",
    "nameEn": "Samosa Pack (3 Pcs)",
    "legacyEn": [
      "Samosa Pack (3 Pcs)"
    ],
    "descHi": "3 गरमा-गरम खस्ता समोसा हरी और मीठी इमली चटनी के साथ — 1 क्लिक में ₹60 न्यूनतम ऑर्डर पूरा!",
    "descEn": "3 hot crispy samosas served with green & sweet tamarind chutney.",
    "category": "Snacks",
    "sellingPrice": 66,
    "makingCost": 45,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 33
  },
  {
    "nameHi": "पार्टी समोसा बॉक्स (5 पीस)",
    "nameEn": "Party Samosa Box (5 Pcs)",
    "legacyEn": [
      "Party Samosa Box (5 Pcs)"
    ],
    "descHi": "परिवार और मेहमानों के लिए 5 गरमा-गरम समोसा चटनी पैक के साथ (₹2 बचत)।",
    "descEn": "5 hot crispy samosas with extra green & tamarind chutney for family (Save ₹2).",
    "category": "Snacks",
    "sellingPrice": 108,
    "makingCost": 75,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 34
  },
  {
    "nameHi": "डबल पैटीज़ पैक (2 पीस)",
    "nameEn": "Patties Pack (2 Pcs)",
    "legacyEn": [
      "Patties Pack (2 Pcs)",
      "Aloo Patties Pack (2 Pcs)",
      "Double Aloo Patties (2 Pcs)"
    ],
    "descHi": "2 खस्ता बेक्ड मसाला पैटीज़ — 1 क्लिक में ₹60 न्यूनतम ऑर्डर पूरा।",
    "descEn": "2 flaky golden baked spiced masala patties.",
    "category": "Snacks",
    "sellingPrice": 64,
    "makingCost": 50,
    "imageUrl": "https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 35
  },
  {
    "nameHi": "डबल ब्रेड पकौड़ा पैक (2 पीस)",
    "nameEn": "Bread Pakora Pack (2 Pcs)",
    "legacyEn": [
      "Bread Pakora Pack (2 Pcs)",
      "Double Bread Pakora (2 Pcs)"
    ],
    "descHi": "2 गरम मसाला आलू स्टफिंग वाले कुरकुरे ब्रेड पकौड़े हरी चटनी के साथ।",
    "descEn": "2 hot crispy potato-stuffed bread pakoras with green chutney.",
    "category": "Snacks",
    "sellingPrice": 60,
    "makingCost": 50,
    "imageUrl": "https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 36
  },
  {
    "nameHi": "डबल वेज बर्गर पैक (2 पीस)",
    "nameEn": "Double Burger Pack (2 Pcs)",
    "legacyEn": [
      "Double Burger Pack (2 Pcs)"
    ],
    "descHi": "2 वेज मसाला आलू टिक्की बर्गर क्रिस्पी सब्ज़ी और स्पेशल सॉस के साथ।",
    "descEn": "2 crispy veg aloo tikki burgers with fresh veggies & house sauce.",
    "category": "Fast Food",
    "sellingPrice": 64,
    "makingCost": 50,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 37
  },
  {
    "nameHi": "फैमिली कचौड़ी सब्ज़ी (2 प्लेट - 4 पीस)",
    "nameEn": "Double Kachori Sabzi (2 Plates)",
    "legacyEn": [
      "Double Kachori Sabzi (2 Plates)"
    ],
    "descHi": "4 खस्ता कचौड़ी और 2 प्लेट गर्मागर्म चटपटी आलू रसेदार सब्ज़ी।",
    "descEn": "4 crispy dal kachoris with 2 generous plates of homestyle aloo sabzi.",
    "category": "Meals",
    "sellingPrice": 44,
    "makingCost": 30,
    "imageUrl": "https://media.istockphoto.com/id/2235590451/photo/traditional-indian-kachori-with-aloo-sabzi-and-chole.jpg?s=612x612&w=0&k=20&c=Yc4eJZiX_Ye7A35TzgDi8LgCerOT2kSSnkg2pS1CSJM=",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 38
  },
  {
    "nameHi": "देसी ट्रायो बॉक्स: समोसा + पैटीज़ + ब्रेड पकौड़ा",
    "nameEn": "Desi Trio Snack Box (Samosa + Patties + Bread Pakora)",
    "legacyEn": [
      "Desi Trio Snack Box (Samosa + Patties + Bread Pakora)"
    ],
    "descHi": "1 समोसा + 1 खस्ता पैटीज़ + 1 ब्रेड पकौड़ा — एक ही बॉक्स में तीनों देसी नाश्ते का स्वाद (₹2 बचत)!",
    "descEn": "1 crispy samosa + 1 flaky patties + 1 bread pakora with chutney (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 82,
    "makingCost": 65,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10 + https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 39
  },
  {
    "nameHi": "1 वेज बर्गर + 4 वेज मोमोज़ कॉम्बो",
    "nameEn": "Burger + 4 Momos Combo",
    "legacyEn": [
      "Burger + 4 Momos Combo"
    ],
    "descHi": "1 क्रिस्पी वेज बर्गर + 4 स्टीम्ड वेज मोमोज़ लाल चटनी के साथ (₹2 बचत)।",
    "descEn": "1 crispy veg burger + 4 hot steamed veg momos with spicy chutney (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 55,
    "makingCost": 45,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 40
  },
  {
    "nameHi": "वेज चाउमीन (मीडियम) + 4 वेज मोमोज़",
    "nameEn": "Veg Chowmein + 4 Momos Combo",
    "legacyEn": [
      "Veg Chowmein + 4 Momos Combo"
    ],
    "descHi": "1 मीडियम प्लेट वेज चाउमीन + 4 स्टीम्ड वेज मोमोज़ लाल चटनी के साथ।",
    "descEn": "1 medium veg chowmein + 4 steamed veg momos with fiery chutney.",
    "category": "Combos",
    "sellingPrice": 60,
    "makingCost": 50,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 41
  },
  {
    "nameHi": "एग चाउमीन (लार्ज) + 4 वेज मोमोज़ कॉम्बो",
    "nameEn": "Egg Chowmein + 4 Momos Combo",
    "legacyEn": [
      "Egg Chowmein + 4 Momos Combo"
    ],
    "descHi": "डबल अंडे वाली गरम लार्ज एग चाउमीन + 4 स्टीम्ड मोमोज़ चटनी के साथ (₹3 बचत)।",
    "descEn": "Hot double-egg large chowmein + 4 steamed momos with spicy red chutney (Save ₹3).",
    "category": "Combos",
    "sellingPrice": 82,
    "makingCost": 70,
    "imageUrl": "https://www.easycookingwithmolly.com/wp-content/uploads/2023/04/indian-style-egg-chow-mein-recipe.jpg + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg",
    "inStock": true,
    "isVeg": false,
    "isPopular": false,
    "sortOrder": 42
  },
  {
    "nameHi": "सुबह का नाश्ता कॉम्बो: 2 समोसा + कचौड़ी सब्ज़ी",
    "nameEn": "Morning Nashta Combo (2 Samosa + Kachori Sabzi)",
    "legacyEn": [
      "Morning Nashta Combo (2 Samosa + Kachori Sabzi)"
    ],
    "descHi": "2 गरम समोसा चटनी के साथ + 1 प्लेट खस्ता कचौड़ी आलू सब्ज़ी (₹2 बचत)।",
    "descEn": "2 hot samosas + 1 plate crispy kachori aloo sabzi (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 64,
    "makingCost": 45,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://media.istockphoto.com/id/2235590451/photo/traditional-indian-kachori-with-aloo-sabzi-and-chole.jpg?s=612x612&w=0&k=20&c=Yc4eJZiX_Ye7A35TzgDi8LgCerOT2kSSnkg2pS1CSJM=",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 43
  },
  {
    "nameHi": "वेज बर्गर + कैंपा ऑरेंज (500 ml)",
    "nameEn": "Desi Burger + Campa Orange (500 ml)",
    "legacyEn": [
      "Desi Burger + Campa Orange (500 ml)"
    ],
    "descHi": "1 क्रिस्पी मसाला आलू टिक्की वेज बर्गर + 1 ठंडी 500 ml कैंपा ऑरेंज बोतल।",
    "descEn": "1 crispy veg burger + 1 chilled 500 ml Campa Orange PET bottle.",
    "category": "Combos",
    "sellingPrice": 52,
    "makingCost": 41,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/885e60d8-f76f-4e69-ace7-909fe6d49618/Campa-Orange-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 44
  },
  {
    "nameHi": "वेज बर्गर + पेप्सी (400 ml बोतल)",
    "nameEn": "Desi Burger + Pepsi (400 ml)",
    "legacyEn": [
      "Desi Burger + Pepsi (400 ml)"
    ],
    "descHi": "1 क्रिस्पी वेज बर्गर + 1 चिल्ड 400 ml पेप्सी प्लास्टिक बोतल।",
    "descEn": "1 crispy veg burger + 1 chilled 400 ml Pepsi PET bottle.",
    "category": "Combos",
    "sellingPrice": 52,
    "makingCost": 42,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 45
  },
  {
    "nameHi": "वेज चाउमीन (मीडियम) + कैंपा कोला (500 ml)",
    "nameEn": "Veg Chowmein + Campa Cola (500 ml)",
    "legacyEn": [
      "Veg Chowmein + Campa Cola (500 ml)"
    ],
    "descHi": "1 मीडियम प्लेट मसालेदार वेज चाउमीन + 1 चिल्ड 500 ml कैंपा कोला बोतल।",
    "descEn": "1 medium spicy veg chowmein + 1 chilled 500 ml Campa Cola PET bottle.",
    "category": "Combos",
    "sellingPrice": 55,
    "makingCost": 46,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 46
  },
  {
    "nameHi": "वेज मोमोज़ (10 पीस) + पेप्सी (400 ml बोतल)",
    "nameEn": "10 Veg Momos + Pepsi (400 ml)",
    "legacyEn": [
      "10 Veg Momos + Pepsi (400 ml)"
    ],
    "descHi": "10 गरमा-गरम स्टीम्ड वेज मोमोज़ लाल चटनी + 1 ठंडी 400 ml पेप्सी बोतल (₹2 बचत)।",
    "descEn": "10 steamed veg momos with spicy chutney + 1 chilled 400 ml Pepsi PET (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 75,
    "makingCost": 57,
    "imageUrl": "https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 47
  },
  {
    "nameHi": "2 समोसा + कैंपा ऑरेंज (500 ml बोतल)",
    "nameEn": "2 Samosa + Campa Orange (500 ml)",
    "legacyEn": [
      "2 Samosa + Campa Orange (500 ml)"
    ],
    "descHi": "2 गरम समोसा चटनी के साथ + 1 चिल्ड 500 ml कैंपा ऑरेंज संतरा बोतल (₹2 बचत)।",
    "descEn": "2 hot samosas with chutney + 1 chilled 500 ml Campa Orange PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 62,
    "makingCost": 46,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/885e60d8-f76f-4e69-ace7-909fe6d49618/Campa-Orange-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 48
  },
  {
    "nameHi": "1 समोसा + 1 वेज बर्गर + कैंपा कोला (500 ml)",
    "nameEn": "Samosa + Burger + Campa Cola Meal",
    "legacyEn": [
      "Samosa + Burger + Campa Cola Meal"
    ],
    "descHi": "1 गरम समोसा + 1 वेज बर्गर + 1 ठंडी 500 ml कैंपा कोला बोतल — फुल ईवनिंग मील (₹2 बचत)।",
    "descEn": "1 hot samosa + 1 veg burger + 1 chilled 500 ml Campa Cola PET (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 72,
    "makingCost": 56,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 49
  },
  {
    "nameHi": "चाइनीज़ पार्टी पैक: बड़ी चाउमीन + 10 मोमोज़ + 1L पेप्सी",
    "nameEn": "Chinese Party Pack: Large Chowmein + 10 Momos + 1L Pepsi",
    "legacyEn": [
      "Chinese Party Pack: Large Chowmein + 10 Momos + 1L Pepsi"
    ],
    "descHi": "1 बड़ी प्लेट वेज चाउमीन + 10 वेज मोमोज़ + 1 बड़ी 1 Litre पेप्सी बोतल — ग्रुप व पार्टी के लिए बेस्ट (₹7 बचत)!",
    "descEn": "1 large veg chowmein + 10 veg momos + 1 big 1 Litre Pepsi PET bottle (Save ₹7).",
    "category": "Combos",
    "sellingPrice": 165,
    "makingCost": 136,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-1500-1500,pr-true,f-auto,q-40,dpr-2/cms/product_variant/a154ec68-0d3a-4f46-b845-8d5a3bea11e1/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 50
  },
  {
    "nameHi": "वेज मोमोज़ (2 पीस)",
    "nameEn": "Veg Momos (2 Pcs)",
    "legacyEn": [
      "Veg Momos (2 Pcs)"
    ],
    "descHi": "तीखी लाल मोमो चटनी के साथ 2 गरमा-गरम स्टीम्ड वेज मोमोज़ — टेस्ट व ऐड-ऑन पैक।",
    "descEn": "2 hot steamed veg dumplings served with spicy red garlic chutney.",
    "category": "Chinese",
    "sellingPrice": 12,
    "makingCost": 8,
    "imageUrl": "https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 51
  },
  {
    "nameHi": "डबल एग चाउमीन फैमिली पैक (2 लार्ज प्लेट)",
    "nameEn": "Double Egg Chowmein (2 Plates)",
    "legacyEn": [
      "Double Egg Chowmein (2 Plates)"
    ],
    "descHi": "2 फुल लार्ज प्लेट अंडा वाली मसाला चाउमीन — अंडा चाउमीन लवर्स के लिए बचत पैक (₹2 बचत)।",
    "descEn": "2 large plates of hot spiced egg chowmein — value pack for 2 (Save ₹2).",
    "category": "Chinese",
    "sellingPrice": 118,
    "makingCost": 100,
    "imageUrl": "https://www.easycookingwithmolly.com/wp-content/uploads/2023/04/indian-style-egg-chow-mein-recipe.jpg",
    "inStock": true,
    "isVeg": false,
    "isPopular": false,
    "sortOrder": 52
  },
  {
    "nameHi": "कपल स्नैक बॉक्स: 2 समोसा + 2 पैटीज़",
    "nameEn": "Couple Snack Box (2 Samosa + 2 Patties)",
    "legacyEn": [
      "Couple Snack Box (2 Samosa + 2 Patties)",
      "Couple Snack Box (2 Samosa + 2 Aloo Patties)"
    ],
    "descHi": "2 खस्ता समोसा + 2 क्रिस्पी पैटीज़ हरी व मीठी चटनी के साथ — चाय और मेहमानों के लिए बेस्ट (₹3 बचत)।",
    "descEn": "2 crispy samosas + 2 flaky patties with green & sweet chutney (Save ₹3).",
    "category": "Combos",
    "sellingPrice": 105,
    "makingCost": 80,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 53
  },
  {
    "nameHi": "2 समोसा + कैंपा कोला (500 ml बोतल)",
    "nameEn": "2 Samosa + Campa Cola (500 ml)",
    "legacyEn": [
      "2 Samosa + Campa Cola (500 ml)"
    ],
    "descHi": "2 गरमा-गरम समोसा चटनी + 1 चिल्ड 500 ml कैंपा कोला प्लास्टिक बोतल (₹2 बचत)।",
    "descEn": "2 hot samosas with chutney + 1 chilled 500 ml Campa Cola PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 62,
    "makingCost": 46,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 54
  },
  {
    "nameHi": "2 पैटीज़ + माउंटेन ड्यू (400 ml बोतल)",
    "nameEn": "2 Patties + Mountain Dew (400 ml)",
    "legacyEn": [
      "2 Patties + Mountain Dew (400 ml)",
      "2 Aloo Patties + Mountain Dew (400 ml)"
    ],
    "descHi": "2 खस्ता मसाला पैटीज़ + 1 ठंडी 400 ml माउंटेन ड्यू प्लास्टिक बोतल (₹2 बचत)।",
    "descEn": "2 flaky masala patties + 1 chilled 400 ml Mountain Dew PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 82,
    "makingCost": 67,
    "imageUrl": "https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1000-1000,pr-true,f-auto,q-40,dpr-2/cms/product_variant/fefaf768-d602-49ef-aa9d-28ea8e917336/Mountain-Dew-Soft-Drink-PET-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 55
  },
  {
    "nameHi": "2 ब्रेड पकौड़ा + कैंपा ऑरेंज (500 ml)",
    "nameEn": "2 Bread Pakora + Campa Orange (500 ml)",
    "legacyEn": [
      "2 Bread Pakora + Campa Orange (500 ml)"
    ],
    "descHi": "2 गरम आलू ब्रेड पकौड़े चटनी के साथ + 1 चिल्ड 500 ml कैंपा ऑरेंज बोतल।",
    "descEn": "2 hot stuffed bread pakoras + 1 chilled 500 ml Campa Orange PET bottle.",
    "category": "Combos",
    "sellingPrice": 80,
    "makingCost": 66,
    "imageUrl": "https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/885e60d8-f76f-4e69-ace7-909fe6d49618/Campa-Orange-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 56
  },
  {
    "nameHi": "वेज बर्गर + कैंपा गोल्ड बूस्ट कैन (185 ml)",
    "nameEn": "Desi Burger + Campa Gold Can (185 ml)",
    "legacyEn": [
      "Desi Burger + Campa Gold Can (185 ml)"
    ],
    "descHi": "1 क्रिस्पी वेज आलू टिक्की बर्गर + 1 चिल्ड कैंपा गोल्ड एनर्जी कैन (185 ml)।",
    "descEn": "1 crispy veg burger + 1 chilled 185 ml Campa Gold Boost energy can.",
    "category": "Combos",
    "sellingPrice": 62,
    "makingCost": 49,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/4c3e00f1-91d0-460a-ac49-ae5fb29cc823/Campa-Gold-Boost-Energy-Drink.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 57
  },
  {
    "nameHi": "छोटी वेज चाउमीन + पेप्सी (400 ml बोतल)",
    "nameEn": "Small Veg Chowmein + Pepsi (400 ml)",
    "legacyEn": [
      "Small Veg Chowmein + Pepsi (400 ml)"
    ],
    "descHi": "1 छोटी प्लेट देसी वेज चाउमीन + 1 चिल्ड 400 ml पेप्सी प्लास्टिक बोतल — बजट कॉम्बो।",
    "descEn": "1 small plate spicy veg chowmein + 1 chilled 400 ml Pepsi PET bottle.",
    "category": "Combos",
    "sellingPrice": 45,
    "makingCost": 37,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 58
  },
  {
    "nameHi": "वेज मोमोज़ (10 पीस) + माउंटेन ड्यू (400 ml)",
    "nameEn": "10 Veg Momos + Mountain Dew (400 ml)",
    "legacyEn": [
      "10 Veg Momos + Mountain Dew (400 ml)"
    ],
    "descHi": "10 स्टीम्ड वेज मोमोज़ तीखी लाल चटनी के साथ + 1 चिल्ड 400 ml माउंटेन ड्यू (₹2 बचत)।",
    "descEn": "10 steamed veg momos with spicy red chutney + 1 chilled 400 ml Mountain Dew (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 75,
    "makingCost": 57,
    "imageUrl": "https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1000-1000,pr-true,f-auto,q-40,dpr-2/cms/product_variant/fefaf768-d602-49ef-aa9d-28ea8e917336/Mountain-Dew-Soft-Drink-PET-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 59
  },
  {
    "nameHi": "मेगा ग्रुप कॉम्बो: 2 बर्गर + 10 मोमोज़ + 1.25L ड्यू",
    "nameEn": "Mega Group Combo: 2 Burgers + 10 Momos + 1.25L Dew",
    "legacyEn": [
      "Mega Group Combo: 2 Burgers + 10 Momos + 1.25L Dew"
    ],
    "descHi": "2 वेज बर्गर + 10 वेज मोमोज़ + 1 बड़ी 1.25 Litre माउंटेन ड्यू — दोस्तों और परिवार के लिए सुपरहिट (₹7 बचत)!",
    "descEn": "2 veg burgers + 10 veg momos + 1 big 1.25 Litre Mountain Dew PET bottle (Save ₹7).",
    "category": "Combos",
    "sellingPrice": 169,
    "makingCost": 137,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://fetchnbuy.in/cdn/shop/products/61b6jrE4fAL._SL1500_ce2895fc-6734-4ea9-a065-e5a70b6fc7fc_grande.jpg?v=1662545035",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 60
  },
  {
    "nameHi": "डबल वेज चाउमीन पैक (2 मीडियम प्लेट)",
    "nameEn": "Double Veg Chowmein Pack (2 Plates)",
    "legacyEn": [
      "Double Veg Chowmein Pack (2 Plates)"
    ],
    "descHi": "2 मीडियम प्लेट मसालेदार देसी वेज चाउमीन — दोस्तों व परिवार के लिए शेयरिंग पैक।",
    "descEn": "2 medium plates of street-style veg chowmein — sharing pack for 2.",
    "category": "Chinese",
    "sellingPrice": 70,
    "makingCost": 60,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 61
  },
  {
    "nameHi": "फैमिली समोसा बॉक्स (4 पीस)",
    "nameEn": "Family Samosa Box (4 Pcs)",
    "legacyEn": [
      "Family Samosa Box (4 Pcs)"
    ],
    "descHi": "4 गरमा-गरम खस्ता समोसा हरी और मीठी इमली चटनी के साथ — 4 लोगों का परफेक्ट नाश्ता (₹2 बचत)।",
    "descEn": "4 hot crispy potato samosas served with green & sweet tamarind chutney (Save ₹2).",
    "category": "Snacks",
    "sellingPrice": 86,
    "makingCost": 60,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 62
  },
  {
    "nameHi": "एग चाउमीन (छोटी प्लेट)",
    "nameEn": "Egg Chowmein (Small)",
    "legacyEn": [
      "Egg Chowmein (Small)"
    ],
    "descHi": "अंडे और तीखे देसी मसालों वाली गरमा-गरम एग चाउमीन (छोटी प्लेट)।",
    "descEn": "Small single-serve wok-tossed egg chowmein with veggies & chili sauce.",
    "category": "Chinese",
    "sellingPrice": 40,
    "makingCost": 30,
    "imageUrl": "https://www.easycookingwithmolly.com/wp-content/uploads/2023/04/indian-style-egg-chow-mein-recipe.jpg",
    "inStock": true,
    "isVeg": false,
    "isPopular": false,
    "sortOrder": 63
  },
  {
    "nameHi": "पेप्सी फैमिली बोतल (1.25 Litre प्लास्टिक)",
    "nameEn": "Pepsi Family Bottle (1.25 L PET)",
    "legacyEn": [
      "Pepsi Family Bottle (1.25 L PET)",
      "Pepsi Party Bottle (1.25 Litre PET"
    ],
    "descHi": "बर्फ जैसी ठंडी 1.25 लीटर पेप्सी की बड़ी प्लास्टिक बोतल — पार्टी व परिवार के लिए।",
    "descEn": "Chilled 1.25 Litre Pepsi family plastic bottle for group sharing.",
    "category": "Cold Drinks",
    "sellingPrice": 55,
    "makingCost": 47,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-1500-1500,pr-true,f-auto,q-40,dpr-2/cms/product_variant/a154ec68-0d3a-4f46-b845-8d5a3bea11e1/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 64
  },
  {
    "nameHi": "1 वेज बर्गर + 1 पैटीज़ कॉम्बो",
    "nameEn": "Burger + Patties Combo",
    "legacyEn": [
      "Burger + Patties Combo",
      "Burger + Aloo Patties Combo"
    ],
    "descHi": "1 क्रिस्पी वेज बर्गर + 1 खस्ता पैटीज़ — पेट भर नाश्ता कॉम्बो (₹2 बचत)।",
    "descEn": "1 crispy veg burger + 1 flaky patties — filling snack combo (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 62,
    "makingCost": 50,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 65
  },
  {
    "nameHi": "1 वेज बर्गर + 1 ब्रेड पकौड़ा कॉम्बो",
    "nameEn": "Burger + Bread Pakora Combo",
    "legacyEn": [
      "Burger + Bread Pakora Combo"
    ],
    "descHi": "1 क्रिस्पी वेज बर्गर + 1 गरमा-गरम ब्रेड पकौड़ा हरी चटनी के साथ।",
    "descEn": "1 crispy veg burger + 1 hot crispy bread pakora with green chutney.",
    "category": "Combos",
    "sellingPrice": 62,
    "makingCost": 50,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 66
  },
  {
    "nameHi": "वेज चाउमीन (मीडियम) + 1 बर्गर कॉम्बो",
    "nameEn": "Veg Chowmein + Burger Combo",
    "legacyEn": [
      "Veg Chowmein + Burger Combo"
    ],
    "descHi": "1 मीडियम प्लेट वेज चाउमीन + 1 क्रिस्पी वेज बर्गर — फुल ईवनिंग ट्रीट (₹2 बचत)!",
    "descEn": "1 medium spicy veg chowmein + 1 crispy veg burger (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 65,
    "makingCost": 55,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 67
  },
  {
    "nameHi": "एग चाउमीन (लार्ज) + 1 बर्गर कॉम्बो",
    "nameEn": "Egg Chowmein + Burger Combo",
    "legacyEn": [
      "Egg Chowmein + Burger Combo"
    ],
    "descHi": "डबल अंडे वाली गरम लार्ज एग चाउमीन + 1 वेज बर्गर — हैवी कॉम्बो (₹3 बचत)।",
    "descEn": "Hot double-egg large chowmein + 1 veg burger — hearty combo meal (Save ₹3).",
    "category": "Combos",
    "sellingPrice": 89,
    "makingCost": 75,
    "imageUrl": "https://www.easycookingwithmolly.com/wp-content/uploads/2023/04/indian-style-egg-chow-mein-recipe.jpg + https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80",
    "inStock": true,
    "isVeg": false,
    "isPopular": false,
    "sortOrder": 68
  },
  {
    "nameHi": "2 पैटीज़ + पेप्सी (400 ml बोतल)",
    "nameEn": "2 Patties + Pepsi (400 ml)",
    "legacyEn": [
      "2 Patties + Pepsi (400 ml)",
      "2 Aloo Patties + Pepsi (400 ml)"
    ],
    "descHi": "2 खस्ता मसाला पैटीज़ + 1 ठंडी 400 ml पेप्सी सील्ड प्लास्टिक बोतल (₹2 बचत)।",
    "descEn": "2 flaky masala patties + 1 chilled 400 ml Pepsi sealed PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 82,
    "makingCost": 67,
    "imageUrl": "https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 69
  },
  {
    "nameHi": "वेज चाउमीन (मीडियम) + पेप्सी (400 ml बोतल)",
    "nameEn": "Veg Chowmein + Pepsi (400 ml)",
    "legacyEn": [
      "Veg Chowmein + Pepsi (400 ml)"
    ],
    "descHi": "1 मीडियम प्लेट देसी वेज चाउमीन + 1 चिल्ड 400 ml पेप्सी प्लास्टिक बोतल।",
    "descEn": "1 medium plate spicy veg chowmein + 1 chilled 400 ml Pepsi PET bottle.",
    "category": "Combos",
    "sellingPrice": 55,
    "makingCost": 47,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 70
  },
  {
    "nameHi": "एग चाउमीन (लार्ज) + माउंटेन ड्यू (400 ml)",
    "nameEn": "Egg Chowmein + Mountain Dew (400 ml)",
    "legacyEn": [
      "Egg Chowmein + Mountain Dew (400 ml)"
    ],
    "descHi": "डबल अंडे वाली गरम लार्ज चाउमीन + 1 ठंडी 400 ml माउंटेन ड्यू प्लास्टिक बोतल (₹2 बचत)।",
    "descEn": "Hot double-egg large chowmein + 1 chilled 400 ml Mountain Dew PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 78,
    "makingCost": 67,
    "imageUrl": "https://www.easycookingwithmolly.com/wp-content/uploads/2023/04/indian-style-egg-chow-mein-recipe.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1000-1000,pr-true,f-auto,q-40,dpr-2/cms/product_variant/fefaf768-d602-49ef-aa9d-28ea8e917336/Mountain-Dew-Soft-Drink-PET-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": false,
    "isPopular": false,
    "sortOrder": 71
  },
  {
    "nameHi": "वेज मोमोज़ (10 पीस) + कैंपा कोला (500 ml)",
    "nameEn": "10 Veg Momos + Campa Cola (500 ml)",
    "legacyEn": [
      "10 Veg Momos + Campa Cola (500 ml)"
    ],
    "descHi": "10 गरम स्टीम्ड वेज मोमोज़ लाल चटनी + 1 ठंडी 500 ml कैंपा कोला बोतल (₹2 बचत)।",
    "descEn": "10 steamed veg momos with spicy red chutney + 1 chilled 500 ml Campa Cola (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 75,
    "makingCost": 56,
    "imageUrl": "https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 72
  },
  {
    "nameHi": "कोल्ड ड्रिंक पार्टी पैक: 1L पेप्सी + 1.25L ड्यू",
    "nameEn": "Cold Drink Party Pack: 1L Pepsi + 1.25L Dew",
    "legacyEn": [
      "Cold Drink Party Pack: 1L Pepsi + 1.25L Dew"
    ],
    "descHi": "1 बड़ी 1 Litre पेप्सी + 1 बड़ी 1.25 Litre माउंटेन ड्यू चिल्ड बोतल — पार्टी व मेहमानों के लिए।",
    "descEn": "1 chilled 1 Litre Pepsi PET + 1 chilled 1.25 Litre Mountain Dew PET.",
    "category": "Cold Drinks",
    "sellingPrice": 110,
    "makingCost": 93,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-1500-1500,pr-true,f-auto,q-40,dpr-2/cms/product_variant/a154ec68-0d3a-4f46-b845-8d5a3bea11e1/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg + https://fetchnbuy.in/cdn/shop/products/61b6jrE4fAL._SL1500_ce2895fc-6734-4ea9-a065-e5a70b6fc7fc_grande.jpg?v=1662545035",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 73
  },
  {
    "nameHi": "फ़्री-डिलीवरी सुपर पैक: 2 बर्गर + चाउमीन + 10 मोमोज़ + 1L पेप्सी",
    "nameEn": "Free-Delivery Super Feast: 2 Burgers + Chowmein + 10 Momos + 1L Pepsi",
    "legacyEn": [
      "Free-Delivery Super Feast: 2 Burgers + Chowmein + 10 Momos + 1L Pepsi"
    ],
    "descHi": "2 वेज बर्गर + 1 मीडियम वेज चाउमीन + 10 वेज मोमोज़ + 1 Litre पेप्सी — ₹199+ फ़्री डिलीवरी (₹6 बचत)!",
    "descEn": "2 veg burgers + 1 medium veg chowmein + 10 veg momos + 1L Pepsi — Free Delivery (Save ₹6)!",
    "category": "Combos",
    "sellingPrice": 205,
    "makingCost": 166,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-1500-1500,pr-true,f-auto,q-40,dpr-2/cms/product_variant/a154ec68-0d3a-4f46-b845-8d5a3bea11e1/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 74
  },
  {
    "nameHi": "बड़ी वेज चाउमीन + पेप्सी (400 ml बोतल)",
    "nameEn": "Large Veg Chowmein + Pepsi (400 ml)",
    "legacyEn": [
      "Large Veg Chowmein + Pepsi (400 ml)"
    ],
    "descHi": "1 फुल बड़ी प्लेट वेज चाउमीन + 1 चिल्ड 400 ml पेप्सी सील्ड बोतल (₹2 बचत)।",
    "descEn": "1 large full plate veg chowmein + 1 chilled 400 ml Pepsi PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 78,
    "makingCost": 67,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 75
  },
  {
    "nameHi": "वेज चाउमीन (मीडियम) + कैंपा ऑरेंज (500 ml)",
    "nameEn": "Veg Chowmein + Campa Orange (500 ml)",
    "legacyEn": [
      "Veg Chowmein + Campa Orange (500 ml)"
    ],
    "descHi": "1 मीडियम प्लेट मसालेदार वेज चाउमीन + 1 ठंडी 500 ml कैंपा ऑरेंज बोतल।",
    "descEn": "1 medium spicy veg chowmein + 1 chilled 500 ml Campa Orange PET bottle.",
    "category": "Combos",
    "sellingPrice": 55,
    "makingCost": 46,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/885e60d8-f76f-4e69-ace7-909fe6d49618/Campa-Orange-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 76
  },
  {
    "nameHi": "वेज मोमोज़ (10 पीस) + कैंपा ऑरेंज (500 ml)",
    "nameEn": "10 Veg Momos + Campa Orange (500 ml)",
    "legacyEn": [
      "10 Veg Momos + Campa Orange (500 ml)"
    ],
    "descHi": "10 स्टीम्ड वेज मोमोज़ तीखी लाल चटनी + 1 ठंडी 500 ml कैंपा ऑरेंज बोतल (₹2 बचत)।",
    "descEn": "10 hot steamed veg momos with spicy red chutney + 1 chilled 500 ml Campa Orange (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 75,
    "makingCost": 56,
    "imageUrl": "https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/885e60d8-f76f-4e69-ace7-909fe6d49618/Campa-Orange-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 77
  },
  {
    "nameHi": "2 पैटीज़ + कैंपा ऑरेंज (500 ml)",
    "nameEn": "2 Patties + Campa Orange (500 ml)",
    "legacyEn": [
      "2 Patties + Campa Orange (500 ml)",
      "2 Aloo Patties + Campa Orange (500 ml)"
    ],
    "descHi": "2 खस्ता मसाला पैटीज़ + 1 चिल्ड 500 ml कैंपा ऑरेंज प्लास्टिक बोतल (₹2 बचत)।",
    "descEn": "2 flaky masala patties + 1 chilled 500 ml Campa Orange PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 82,
    "makingCost": 66,
    "imageUrl": "https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/885e60d8-f76f-4e69-ace7-909fe6d49618/Campa-Orange-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 78
  },
  {
    "nameHi": "2 ब्रेड पकौड़ा + कैंपा कोला (500 ml बोतल)",
    "nameEn": "2 Bread Pakora + Campa Cola (500 ml)",
    "legacyEn": [
      "2 Bread Pakora + Campa Cola (500 ml)"
    ],
    "descHi": "2 गरम आलू ब्रेड पकौड़े चटनी के साथ + 1 चिल्ड 500 ml कैंपा कोला बोतल।",
    "descEn": "2 hot stuffed bread pakoras + 1 chilled 500 ml Campa Cola PET bottle.",
    "category": "Combos",
    "sellingPrice": 80,
    "makingCost": 66,
    "imageUrl": "https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 79
  },
  {
    "nameHi": "2 ब्रेड पकौड़ा + माउंटेन ड्यू (400 ml)",
    "nameEn": "2 Bread Pakora + Mountain Dew (400 ml)",
    "legacyEn": [
      "2 Bread Pakora + Mountain Dew (400 ml)"
    ],
    "descHi": "2 गरम मसाला आलू ब्रेड पकौड़े + 1 ठंडी 400 ml माउंटेन ड्यू बोतल।",
    "descEn": "2 hot stuffed bread pakoras + 1 chilled 400 ml Mountain Dew PET bottle.",
    "category": "Combos",
    "sellingPrice": 80,
    "makingCost": 67,
    "imageUrl": "https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1000-1000,pr-true,f-auto,q-40,dpr-2/cms/product_variant/fefaf768-d602-49ef-aa9d-28ea8e917336/Mountain-Dew-Soft-Drink-PET-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 80
  },
  {
    "nameHi": "कचौड़ी सब्ज़ी + 1 समोसा + कैंपा कोला (500 ml)",
    "nameEn": "Kachori Sabzi + Samosa + Campa Cola (500 ml)",
    "legacyEn": [
      "Kachori Sabzi + Samosa + Campa Cola (500 ml)"
    ],
    "descHi": "2 खस्ता कचौड़ी आलू सब्ज़ी + 1 गरम समोसा + 1 चिल्ड 500 ml कैंपा कोला (₹2 बचत)।",
    "descEn": "2 crispy kachori sabzi + 1 hot samosa + 1 chilled 500 ml Campa Cola bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 62,
    "makingCost": 46,
    "imageUrl": "https://media.istockphoto.com/id/2235590451/photo/traditional-indian-kachori-with-aloo-sabzi-and-chole.jpg?s=612x612&w=0&k=20&c=Yc4eJZiX_Ye7A35TzgDi8LgCerOT2kSSnkg2pS1CSJM= + https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 81
  },
  {
    "nameHi": "1 समोसा + 1 वेज बर्गर + पेप्सी (400 ml बोतल)",
    "nameEn": "Samosa + Burger + Pepsi (400 ml)",
    "legacyEn": [
      "Samosa + Burger + Pepsi (400 ml)"
    ],
    "descHi": "1 गरम समोसा + 1 वेज बर्गर + 1 ठंडी 400 ml पेप्सी बोतल (₹2 बचत)।",
    "descEn": "1 hot samosa + 1 veg burger + 1 chilled 400 ml Pepsi PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 72,
    "makingCost": 57,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 82
  },
  {
    "nameHi": "1 वेज बर्गर + 4 मोमोज़ + पेप्सी (400 ml बोतल)",
    "nameEn": "Burger + 4 Momos + Pepsi (400 ml)",
    "legacyEn": [
      "Burger + 4 Momos + Pepsi (400 ml)"
    ],
    "descHi": "1 वेज बर्गर + 4 स्टीम्ड वेज मोमोज़ + 1 ठंडी 400 ml पेप्सी (₹2 बचत)।",
    "descEn": "1 veg burger + 4 steamed veg momos + 1 chilled 400 ml Pepsi PET (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 75,
    "makingCost": 62,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 83
  },
  {
    "nameHi": "वेज चाउमीन (मीडियम) + 4 मोमोज़ + कैंपा कोला (500 ml)",
    "nameEn": "Veg Chowmein + 4 Momos + Campa Cola (500 ml)",
    "legacyEn": [
      "Veg Chowmein + 4 Momos + Campa Cola (500 ml)"
    ],
    "descHi": "1 मीडियम वेज चाउमीन + 4 स्टीम्ड वेज मोमोज़ + 1 चिल्ड 500 ml कैंपा कोला (₹2 बचत)।",
    "descEn": "1 medium veg chowmein + 4 steamed veg momos + 1 chilled 500 ml Campa Cola (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 78,
    "makingCost": 66,
    "imageUrl": "https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 84
  },
  {
    "nameHi": "एग चाउमीन (लार्ज) + 4 मोमोज़ + माउंटेन ड्यू (400 ml)",
    "nameEn": "Egg Chowmein + 4 Momos + Dew (400 ml)",
    "legacyEn": [
      "Egg Chowmein + 4 Momos + Dew (400 ml)"
    ],
    "descHi": "डबल अंडा लार्ज एग चाउमीन + 4 स्टीम्ड मोमोज़ + 1 ठंडी 400 ml माउंटेन ड्यू (₹3 बचत)।",
    "descEn": "Hot double-egg large chowmein + 4 steamed momos + 1 chilled 400 ml Mountain Dew (Save ₹3).",
    "category": "Combos",
    "sellingPrice": 102,
    "makingCost": 87,
    "imageUrl": "https://www.easycookingwithmolly.com/wp-content/uploads/2023/04/indian-style-egg-chow-mein-recipe.jpg + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1000-1000,pr-true,f-auto,q-40,dpr-2/cms/product_variant/fefaf768-d602-49ef-aa9d-28ea8e917336/Mountain-Dew-Soft-Drink-PET-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": false,
    "isPopular": false,
    "sortOrder": 85
  },
  {
    "nameHi": "4-इन-1 ऑल-राउंडर पैक: समोसा + पैटीज़ + बर्गर + कैंपा ऑरेंज",
    "nameEn": "4-in-1 All-Rounder: Samosa + Patties + Burger + Campa Orange",
    "legacyEn": [
      "4-in-1 All-Rounder: Samosa + Patties + Burger + Campa Orange"
    ],
    "descHi": "1 समोसा + 1 खस्ता पैटीज़ + 1 वेज बर्गर + 1 चिल्ड 500 ml कैंपा ऑरेंज (₹4 बचत)।",
    "descEn": "1 samosa + 1 flaky patties + 1 veg burger + 1 chilled 500 ml Campa Orange (Save ₹4).",
    "category": "Combos",
    "sellingPrice": 102,
    "makingCost": 81,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10 + https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/885e60d8-f76f-4e69-ace7-909fe6d49618/Campa-Orange-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 86
  },
  {
    "nameHi": "2 पैटीज़ + 2 ब्रेड पकौड़ा + 1L पेप्सी पार्टी बॉक्स",
    "nameEn": "2 Patties + 2 Bread Pakora + 1L Pepsi Box",
    "legacyEn": [
      "2 Patties + 2 Bread Pakora + 1L Pepsi Box"
    ],
    "descHi": "2 खस्ता पैटीज़ + 2 गरम ब्रेड पकौड़ा + 1 बड़ी 1 Litre पेप्सी बोतल — चाय-पार्टी पैक (₹5 बचत)।",
    "descEn": "2 flaky patties + 2 bread pakoras + 1 big 1 Litre Pepsi PET bottle (Save ₹5).",
    "category": "Combos",
    "sellingPrice": 174,
    "makingCost": 146,
    "imageUrl": "https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10 + https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-1500-1500,pr-true,f-auto,q-40,dpr-2/cms/product_variant/a154ec68-0d3a-4f46-b845-8d5a3bea11e1/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 87
  },
  {
    "nameHi": "फ़्री-डिलीवरी फैमिली फ़ीस्ट: 4 समोसा + 2 कचौड़ी + 2 पैटीज़ + 1.25L ड्यू",
    "nameEn": "Free-Delivery Family Feast: 4 Samosa + 2 Kachori + 2 Patties + 1.25L Dew",
    "legacyEn": [
      "Free-Delivery Family Feast: 4 Samosa + 2 Kachori + 2 Patties + 1.25L Dew"
    ],
    "descHi": "4 समोसा + 2 प्लेट कचौड़ी सब्ज़ी + 2 खस्ता पैटीज़ + 1.25L माउंटेन ड्यू — ₹199+ फ़्री डिलीवरी (₹12 बचत)!",
    "descEn": "4 samosas + 2 kachori sabzi + 2 flaky patties + 1.25L Mountain Dew — Free Delivery (Save ₹12)!",
    "category": "Combos",
    "sellingPrice": 239,
    "makingCost": 187,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://media.istockphoto.com/id/2235590451/photo/traditional-indian-kachori-with-aloo-sabzi-and-chole.jpg?s=612x612&w=0&k=20&c=Yc4eJZiX_Ye7A35TzgDi8LgCerOT2kSSnkg2pS1CSJM= + https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10 + https://fetchnbuy.in/cdn/shop/products/61b6jrE4fAL._SL1500_ce2895fc-6734-4ea9-a065-e5a70b6fc7fc_grande.jpg?v=1662545035",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 88
  },
  {
    "nameHi": "कैंपा गोल्ड बूस्ट डबल कैन पैक (185 ml × 2)",
    "nameEn": "Campa Gold Boost Duo (2 Cans)",
    "legacyEn": [
      "Campa Gold Boost Duo (2 Cans)"
    ],
    "descHi": "2 चिल्ड 185 ml कैंपा गोल्ड बूस्ट एनर्जी ड्रिंक कैन — 1 क्लिक में ₹60 न्यूनतम ऑर्डर पूरा।",
    "descEn": "2 chilled 185 ml Campa Gold Boost energy cans — crosses ₹60 min order in 1 tap.",
    "category": "Beverages",
    "sellingPrice": 60,
    "makingCost": 48,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/4c3e00f1-91d0-460a-ac49-ae5fb29cc823/Campa-Gold-Boost-Energy-Drink.jpg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 89
  },
  {
    "nameHi": "डबल HELL एनर्जी ड्रिंक कैन पैक (250 ml × 2)",
    "nameEn": "Double HELL Energy Pack (2 Cans)",
    "legacyEn": [
      "Double HELL Energy Pack (2 Cans)"
    ],
    "descHi": "2 चिल्ड 250 ml HELL क्लासिक एनर्जी ड्रिंक कैन पैक — ₹60 MRP प्रति कैन।",
    "descEn": "2 chilled 250 ml HELL Classic energy drink cans value duo pack.",
    "category": "Beverages",
    "sellingPrice": 120,
    "makingCost": 98,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-1085-1085,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9a193d32-4814-4cfe-adf8-8e05fc4fed67/HELL-Energy-Drink-Classic-Canned-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 90
  },
  {
    "nameHi": "फैमिली कचौड़ी सब्ज़ी (2 प्लेट) + कैंपा कोला (500 ml)",
    "nameEn": "Double Kachori Sabzi + Campa Cola (500 ml)",
    "legacyEn": [
      "Double Kachori Sabzi + Campa Cola (500 ml)"
    ],
    "descHi": "2 प्लेट खस्ता कचौड़ी आलू सब्ज़ी (4 पीस) + 1 चिल्ड 500 ml कैंपा कोला बोतल (₹2 बचत)।",
    "descEn": "2 plates crispy kachori aloo sabzi (4 pcs) + 1 chilled 500 ml Campa Cola PET (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 62,
    "makingCost": 46,
    "imageUrl": "https://media.istockphoto.com/id/2235590451/photo/traditional-indian-kachori-with-aloo-sabzi-and-chole.jpg?s=612x612&w=0&k=20&c=Yc4eJZiX_Ye7A35TzgDi8LgCerOT2kSSnkg2pS1CSJM= + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 91
  },
  {
    "nameHi": "1 पैटीज़ + 1 ब्रेड पकौड़ा + पेप्सी (400 ml बोतल)",
    "nameEn": "Patties + Bread Pakora + Pepsi (400 ml)",
    "legacyEn": [
      "Patties + Bread Pakora + Pepsi (400 ml)"
    ],
    "descHi": "1 खस्ता पैटीज़ + 1 गरम ब्रेड पकौड़ा + 1 ठंडी 400 ml पेप्सी बोतल (₹2 बचत)।",
    "descEn": "1 flaky patties + 1 hot bread pakora + 1 chilled 400 ml Pepsi PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 80,
    "makingCost": 67,
    "imageUrl": "https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10 + https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-1321-1321,pr-true,f-auto,q-40,dpr-2/cms/product_variant/382266af-0452-48f6-bfb9-a1e03c6a053a/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 92
  },
  {
    "nameHi": "1 पैटीज़ + 4 वेज मोमोज़ + कैंपा ऑरेंज (500 ml)",
    "nameEn": "Patties + 4 Momos + Campa Orange (500 ml)",
    "legacyEn": [
      "Patties + 4 Momos + Campa Orange (500 ml)"
    ],
    "descHi": "1 खस्ता पैटीज़ + 4 स्टीम्ड वेज मोमोज़ लाल चटनी + 1 चिल्ड 500 ml कैंपा ऑरेंज (₹2 बचत)।",
    "descEn": "1 flaky patties + 4 steamed veg momos + 1 chilled 500 ml Campa Orange (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 75,
    "makingCost": 61,
    "imageUrl": "https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10 + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/885e60d8-f76f-4e69-ace7-909fe6d49618/Campa-Orange-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 93
  },
  {
    "nameHi": "1 ब्रेड पकौड़ा + 4 मोमोज़ + कैंपा कोला (500 ml)",
    "nameEn": "Bread Pakora + 4 Momos + Campa Cola (500 ml)",
    "legacyEn": [
      "Bread Pakora + 4 Momos + Campa Cola (500 ml)"
    ],
    "descHi": "1 गरम ब्रेड पकौड़ा + 4 स्टीम्ड वेज मोमोज़ + 1 ठंडी 500 ml कैंपा कोला बोतल (₹2 बचत)।",
    "descEn": "1 hot bread pakora + 4 steamed veg momos + 1 chilled 500 ml Campa Cola PET (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 73,
    "makingCost": 61,
    "imageUrl": "https://www.vegandietfood.com/wp-content/uploads/2021/10/Bread-Pakora-Recipe.jpg + https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 94
  },
  {
    "nameHi": "वेज बर्गर + कैंपा कोला (500 ml बोतल)",
    "nameEn": "Desi Burger + Campa Cola (500 ml)",
    "legacyEn": [
      "Desi Burger + Campa Cola (500 ml)"
    ],
    "descHi": "1 क्रिस्पी वेज आलू टिक्की बर्गर + 1 ठंडी 500 ml कैंपा कोला प्लास्टिक बोतल।",
    "descEn": "1 crispy veg masala burger + 1 chilled 500 ml Campa Cola PET bottle.",
    "category": "Combos",
    "sellingPrice": 52,
    "makingCost": 41,
    "imageUrl": "https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 95
  },
  {
    "nameHi": "एग चाउमीन (लार्ज) + कैंपा कोला (500 ml बोतल)",
    "nameEn": "Egg Chowmein + Campa Cola (500 ml)",
    "legacyEn": [
      "Egg Chowmein + Campa Cola (500 ml)"
    ],
    "descHi": "डबल अंडे वाली गरम लार्ज एग चाउमीन + 1 चिल्ड 500 ml कैंपा कोला प्लास्टिक बोतल (₹2 बचत)।",
    "descEn": "Hot double-egg large chowmein + 1 chilled 500 ml Campa Cola PET bottle (Save ₹2).",
    "category": "Combos",
    "sellingPrice": 78,
    "makingCost": 66,
    "imageUrl": "https://www.easycookingwithmolly.com/wp-content/uploads/2023/04/indian-style-egg-chow-mein-recipe.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": false,
    "isPopular": false,
    "sortOrder": 96
  },
  {
    "nameHi": "वेज मोमोज़ (10 पीस) + HELL एनर्जी कैन (250 ml)",
    "nameEn": "10 Veg Momos + HELL Can (250 ml)",
    "legacyEn": [
      "10 Veg Momos + HELL Can (250 ml)"
    ],
    "descHi": "10 गरम स्टीम्ड वेज मोमोज़ तीखी लाल चटनी + 1 चिल्ड 250 ml HELL एनर्जी ड्रिंक कैन (₹3 बचत)।",
    "descEn": "10 steamed veg momos with spicy chutney + 1 chilled 250 ml HELL Classic can (Save ₹3).",
    "category": "Combos",
    "sellingPrice": 114,
    "makingCost": 89,
    "imageUrl": "https://someindiangirl.com/wp-content/uploads/2021/08/Paneer-Momo-Vegetable-Paneer-Momo-17-of-19-scaled.jpg + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-1085-1085,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9a193d32-4814-4cfe-adf8-8e05fc4fed67/HELL-Energy-Drink-Classic-Canned-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 97
  },
  {
    "nameHi": "मेगा स्नैक पार्टी: 6 समोसा + 2 पैटीज़ + 1L पेप्सी",
    "nameEn": "Mega Snack Party: 6 Samosa + 2 Patties + 1L Pepsi",
    "legacyEn": [
      "Mega Snack Party: 6 Samosa + 2 Patties + 1L Pepsi"
    ],
    "descHi": "6 गरमा-गरम समोसा + 2 खस्ता पैटीज़ + 1 बड़ी 1 Litre पेप्सी — ₹199+ फ़्री डिलीवरी पार्टी पैक (₹12 बचत)!",
    "descEn": "6 hot samosas + 2 flaky patties + 1 big 1 Litre Pepsi PET — Free Delivery (Save ₹12)!",
    "category": "Combos",
    "sellingPrice": 239,
    "makingCost": 186,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://encrypted-tbn0.gstatic.com/images?q=tbn:ANd9GcT5tmlghErwH3kgJN2TChV6qrAt0ox0JnRpmfvO9lxPrfVl9KkSo1p14SM&s=10 + https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-1500-1500,pr-true,f-auto,q-40,dpr-2/cms/product_variant/a154ec68-0d3a-4f46-b845-8d5a3bea11e1/Pepsi-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 98
  },
  {
    "nameHi": "कैंपा पार्टी 4-बॉटल पैक (2 कोला + 2 ऑरेंज 500 ml)",
    "nameEn": "Campa Party 4-Pack (2 Cola + 2 Orange)",
    "legacyEn": [
      "Campa Party 4-Pack (2 Cola + 2 Orange)"
    ],
    "descHi": "2 चिल्ड कैंपा कोला (500 ml) + 2 चिल्ड कैंपा ऑरेंज (500 ml) — परिवार व दोस्तों का कोल्ड ड्रिंक पैक (₹20/बोतल MRP पर)।",
    "descEn": "2 chilled Campa Cola 500 ml + 2 chilled Campa Orange 500 ml PET bottles at ₹20/bottle MRP.",
    "category": "Cold Drinks",
    "sellingPrice": 80,
    "makingCost": 64,
    "imageUrl": "https://cdn.zeptonow.com/production/ik-seo/tr:w-470,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/9e8b1724-eaf8-4776-9101-e3921654d47e/Campa-Cola-Soft-Drink-Carbonated-Beverage.jpeg + https://cdn.zeptonow.com/production/ik-seo/tr:w-403,ar-4167-4167,pr-true,f-auto,q-40,dpr-2/cms/product_variant/885e60d8-f76f-4e69-ace7-909fe6d49618/Campa-Orange-Soft-Drink-Carbonated-Beverage.jpeg",
    "inStock": true,
    "isVeg": true,
    "isPopular": false,
    "sortOrder": 99
  },
  {
    "nameHi": "संडे स्पेशल महा-कॉम्बो: 2 समोसा + 2 बर्गर + बड़ी वेज चाउमीन + 1.25L ड्यू",
    "nameEn": "Sunday Maha Combo: 2 Samosa + 2 Burgers + Large Veg Chowmein + 1.25L Dew",
    "legacyEn": [
      "Sunday Maha Combo: 2 Samosa + 2 Burgers + Large Veg Chowmein + 1.25L Dew",
      "Sunday Maha Combo: 2 Samosa + 2 Burgers + Veg Chowmein + 1.25L Dew"
    ],
    "descHi": "2 समोसा + 2 वेज बर्गर + 1 बड़ी वेज चाउमीन + 1.25L माउंटेन ड्यू — ₹199+ फ़्री डिलीवरी (₹8 बचत)!",
    "descEn": "2 samosas + 2 veg burgers + 1 large veg chowmein + 1.25L Dew — Free Delivery (Save ₹8)!",
    "category": "Combos",
    "sellingPrice": 215,
    "makingCost": 177,
    "imageUrl": "https://images.unsplash.com/photo-1601050690597-df0568f70950?auto=format&fit=crop&w=600&q=80 + https://images.unsplash.com/photo-1568901346375-23c9450c58cd?auto=format&fit=crop&w=600&q=80 + https://images.unsplash.com/photo-1585032226651-759b368d7246?auto=format&fit=crop&w=600&q=80 + https://fetchnbuy.in/cdn/shop/products/61b6jrE4fAL._SL1500_ce2895fc-6734-4ea9-a065-e5a70b6fc7fc_grande.jpg?v=1662545035",
    "inStock": true,
    "isVeg": true,
    "isPopular": true,
    "sortOrder": 100
  }
];

function normalizeCatalogKey(str) {
  return String(str || '')
    .toLowerCase()
    .replace(/[^a-z0-9\u0900-\u097f]+/g, ' ')
    .trim();
}

app.post('/api/admin/menu/sync-catalog', requireSuperAdmin, async (req, res) => {
  try {
    const existingItems = await MenuItem.find({ shopId: req.scopedShopId }).lean();
    const matchedExistingIds = new Set();
    const bulkOps = [];

    for (const spec of CLEAN_MENU_CATALOG) {
      const aliases = [spec.nameEn, ...(spec.legacyEn || [])].map(normalizeCatalogKey).filter(Boolean);
      const hiKey = normalizeCatalogKey(spec.nameHi);
      const matchDoc = existingItems.find(
        (ex) =>
          !matchedExistingIds.has(String(ex._id)) &&
          (aliases.includes(normalizeCatalogKey(ex.nameEn)) ||
            (hiKey && normalizeCatalogKey(ex.nameHi) === hiKey))
      );

      const fields = {
        shopId: req.scopedShopId,
        nameHi: spec.nameHi,
        nameEn: spec.nameEn,
        descHi: spec.descHi || '',
        descEn: spec.descEn || '',
        category: normalizeMainCategory(spec.category, 'FOOD_BAKERY'),
        sellingPrice: Number(spec.sellingPrice) || 0,
        makingCost: Number(spec.makingCost) || 0,
        imageUrl: spec.imageUrl || '',
        inStock: spec.inStock !== undefined ? Boolean(spec.inStock) : true,
        isVeg: spec.isVeg !== undefined ? Boolean(spec.isVeg) : true,
        isPopular: Boolean(spec.isPopular),
        sortOrder: Number(spec.sortOrder) || 100,
      };

      if (matchDoc) {
        matchedExistingIds.add(String(matchDoc._id));
        bulkOps.push({
          updateOne: {
            filter: { _id: matchDoc._id, shopId: req.scopedShopId },
            update: { $set: fields },
          },
        });
      } else {
        bulkOps.push({
          insertOne: {
            document: { ...fields, stockCount: null },
          },
        });
      }
    }

    const toDeleteIds = existingItems
      .filter((ex) => !matchedExistingIds.has(String(ex._id)))
      .map((ex) => ex._id);

    if (toDeleteIds.length > 0) {
      bulkOps.push({
        deleteMany: {
          filter: { _id: { $in: toDeleteIds }, shopId: req.scopedShopId },
        },
      });
    }

    if (bulkOps.length > 0) {
      await MenuItem.bulkWrite(bulkOps, { ordered: false });
    }

    if (req.scopedShop && req.scopedShop.isDefault) {
      await Shop.updateOne(
        { _id: req.scopedShopId },
        { $set: { deliveryCharge: 0, freeDeliveryAbove: 0 } }
      );
    }

    invalidatePublicReadCache(req.scopedShopId);
    res.json({
      ok: true,
      syncedCount: CLEAN_MENU_CATALOG.length,
      removedCount: toDeleteIds.length,
    });
  } catch (err) {
    console.error('POST /api/admin/menu/sync-catalog error:', err);
    res.status(500).json({ error: 'Failed to sync master catalog.' });
  }
});

// --- STORE SETTINGS & BLOCKED NUMBERS (PER-SHOP SCOPED) ---

app.get('/api/admin/settings', requireAdmin, async (req, res) => {
  try {
    const [brand, shop, blockedNumbers] = await Promise.all([
      getBrandConfig(),
      Shop.findById(req.scopedShopId).populate('villageId').lean(),
      BlockedNumber.find({ $or: [{ shopId: null }, { shopId: req.scopedShopId }] }).sort({ blockedAt: -1 }).lean(),
    ]);
    const settings = mapShopToStoreSettings(shop, shop?.villageId, brand);
    res.json({ settings, blockedNumbers });
  } catch (err) {
    console.error('GET /api/admin/settings error:', err);
    res.status(500).json({ error: 'Failed to fetch settings.' });
  }
});

app.put('/api/admin/settings', requireAdmin, async (req, res) => {
  try {
    const {
      shopType,
      shopBannerUrl,
      shopNameHi,
      shopNameEn,
      taglineHi,
      taglineEn,
      isOpen,
      deliveryCharge,
      freeDeliveryAbove,
      minOrderAmount,
      packagingCharge,
      handlingFee,
      smallCartFee,
      smallCartThreshold,
      deliveryRadiusKm,
      deliveryEtaText,
      openHoursHi,
      openHoursEn,
      supportPhone,
      upiId,
      fssaiNumber,
      drugLicenseNumber,
      announcementHi,
      announcementEn,
      timerTitleHi,
      timerTitleEn,
      timerMinutes,
      clearTimer,
      festivalTheme,
      festivalStartAt,
      festivalEndAt,
      festivalBannerText,
      festivalCouponCode,
    } = req.body || {};

    const updates = {};
    const customerFeeFields = ['packagingCharge', 'handlingFee', 'smallCartFee', 'smallCartThreshold'];
    if (req.admin && req.admin.role !== 'SUPER_ADMIN' && customerFeeFields.some((key) => Object.prototype.hasOwnProperty.call(req.body || {}, key))) {
      return res.status(403).json({ code: 'SUPER_ADMIN_FEE_SETTINGS_ONLY', error: 'ग्राहक बिल शुल्क केवल Super Admin बदल सकता है।' });
    }
    const festivalKeys = ['festivalTheme', 'festivalStartAt', 'festivalEndAt', 'festivalBannerText', 'festivalCouponCode'];
    const hasFestivalField = festivalKeys.some((key) => Object.prototype.hasOwnProperty.call(req.body || {}, key));
    if (hasFestivalField && req.admin && req.admin.role !== 'SUPER_ADMIN') {
      return res.status(403).json({ code: 'SUPER_ADMIN_FESTIVAL_ONLY', error: 'फेस्टिवल थीम केवल Super Admin बदल सकता है।' });
    }
    if (shopType !== undefined) updates.shopType = normalizeShopType(shopType);
    if (shopBannerUrl !== undefined) {
      const cleanBanner = sanitizeMenuImageUrl(shopBannerUrl);
      if (!cleanBanner.ok) return res.status(400).json({ error: cleanBanner.error });
      updates.shopBannerUrl = cleanBanner.value.slice(0, 600);
    }
    if (shopNameHi !== undefined && String(shopNameHi).trim()) updates.nameHi = String(shopNameHi).trim();
    if (shopNameEn !== undefined && String(shopNameEn).trim()) updates.nameEn = String(shopNameEn).trim();
    if (taglineHi !== undefined) updates.taglineHi = String(taglineHi).trim().slice(0, 140);
    if (taglineEn !== undefined) updates.taglineEn = String(taglineEn).trim().slice(0, 140);
    if (isOpen !== undefined) updates.isOpen = Boolean(isOpen);
    if (deliveryCharge !== undefined && Number.isFinite(Number(deliveryCharge))) {
      updates.deliveryCharge = 0;
    }
    updates.freeDeliveryAbove = 0;
    if (minOrderAmount !== undefined) {
      if (req.admin?.role !== 'SUPER_ADMIN') {
        return res.status(403).json({ code: 'SUPER_ADMIN_MIN_ORDER_ONLY', error: 'न्यूनतम ऑर्डर राशि केवल Super Admin बदल सकता है।' });
      }
      const minOrder = Number(minOrderAmount);
      if (!Number.isFinite(minOrder) || minOrder < 0) {
        return res.status(400).json({ error: 'न्यूनतम ऑर्डर राशि 0 या उससे अधिक रखें।' });
      }
      updates.minOrderAmount = Math.round(minOrder);
    }
    if (packagingCharge !== undefined) {
      updates.packagingCharge =
        packagingCharge === '' || packagingCharge === null
          ? null
          : Number.isFinite(Number(packagingCharge))
          ? Math.max(0, Math.round(Number(packagingCharge)))
          : 0;
    }
    if (handlingFee !== undefined) {
      updates.handlingFee =
        handlingFee === '' || handlingFee === null
          ? null
          : Number.isFinite(Number(handlingFee))
          ? Math.max(0, Math.round(Number(handlingFee)))
          : 0;
    }
    if (smallCartFee !== undefined) {
      updates.smallCartFee =
        smallCartFee === '' || smallCartFee === null
          ? null
          : Number.isFinite(Number(smallCartFee))
          ? Math.max(0, Math.round(Number(smallCartFee)))
          : 0;
    }
    if (smallCartThreshold !== undefined) {
      updates.smallCartThreshold =
        smallCartThreshold === '' || smallCartThreshold === null
          ? null
          : Number.isFinite(Number(smallCartThreshold))
          ? Math.max(0, Math.round(Number(smallCartThreshold)))
          : 0;
    }
    if (deliveryRadiusKm !== undefined) {
      if (deliveryRadiusKm === null || deliveryRadiusKm === '') updates.deliveryRadiusKm = null;
      else { const radius = Number(deliveryRadiusKm); if (!Number.isFinite(radius) || radius < 0) return res.status(400).json({ error: 'दुकान की अधिकतम दूरी 0 या उससे अधिक रखें।' }); updates.deliveryRadiusKm = radius; }
    }
    if (deliveryEtaText !== undefined && String(deliveryEtaText).trim()) {
      updates.deliveryEtaText = String(deliveryEtaText).trim().slice(0, 40);
    }
    if (openHoursHi !== undefined) updates.openHoursHi = String(openHoursHi).trim();
    if (openHoursEn !== undefined) updates.openHoursEn = String(openHoursEn).trim();
    if (supportPhone !== undefined) updates.supportPhone = String(supportPhone).trim();
    if (upiId !== undefined) updates.upiId = String(upiId).trim();
    if (fssaiNumber !== undefined) updates.fssaiNumber = String(fssaiNumber).trim().slice(0, 30);
    if (drugLicenseNumber !== undefined) updates.drugLicenseNumber = String(drugLicenseNumber).trim().slice(0, 40);
    if (announcementHi !== undefined) updates.announcementHi = String(announcementHi).trim();
    if (announcementEn !== undefined) updates.announcementEn = String(announcementEn).trim();
    if (timerTitleHi !== undefined) updates.timerTitleHi = String(timerTitleHi).trim();
    if (timerTitleEn !== undefined) updates.timerTitleEn = String(timerTitleEn).trim();
    if (clearTimer === true) {
      updates.timerEndsAt = null;
    } else if (timerMinutes !== undefined && timerMinutes !== null && timerMinutes !== '') {
      const mins = Number(timerMinutes);
      if (Number.isFinite(mins)) {
        updates.timerEndsAt = mins > 0 ? new Date(Date.now() + Math.min(1440, mins) * 60000) : null;
      }
    }

    const festivalUpdates = {};
    if (festivalTheme !== undefined) {
      const allowedFestivals = ['off','bubbles','diwali','holi','sankranti','rakhi','navratri','ganesh','janmashtami','shivratri','eid','gurupurab','gangaur','christmas','tiranga','cricket'];
      let cleanTheme = String(festivalTheme || 'off').trim().toLowerCase();
      if (cleanTheme === 'normal') cleanTheme = 'off';
      if (cleanTheme === 'sale') cleanTheme = 'cricket';
      festivalUpdates.festivalTheme = allowedFestivals.includes(cleanTheme) ? cleanTheme : 'off';
    }
    if (festivalStartAt !== undefined) {
      const d = festivalStartAt ? new Date(festivalStartAt) : null;
      festivalUpdates.festivalStartAt = d && !isNaN(d.getTime()) ? d : null;
    }
    if (festivalEndAt !== undefined) {
      const d = festivalEndAt ? new Date(festivalEndAt) : null;
      festivalUpdates.festivalEndAt = d && !isNaN(d.getTime()) ? d : null;
    }
    if (festivalBannerText !== undefined) festivalUpdates.festivalBannerText = String(festivalBannerText || '').trim().slice(0, 200);
    if (festivalCouponCode !== undefined) festivalUpdates.festivalCouponCode = String(festivalCouponCode || '').trim().toUpperCase().slice(0, 20);

    const updatedShop = await Shop.findByIdAndUpdate(
      req.scopedShopId,
      { $set: updates },
      { returnDocument: 'after' }
    )
      .populate('villageId')
      .lean();
    if (!updatedShop) return res.status(404).json({ error: 'Shop not found.' });

    if (updatedShop.isDefault) {
      await StoreSettings.findOneAndUpdate(
        { key: 'default' },
        {
          $set: {
            shopNameHi: updatedShop.nameHi,
            shopNameEn: updatedShop.nameEn,
            isOpen: updatedShop.isOpen,
            deliveryCharge: updatedShop.deliveryCharge,
            freeDeliveryAbove: updatedShop.freeDeliveryAbove,
            minOrderAmount: updatedShop.minOrderAmount,
            deliveryRadiusKm: updatedShop.deliveryRadiusKm,
            openHoursHi: updatedShop.openHoursHi,
            openHoursEn: updatedShop.openHoursEn,
            supportPhone: updatedShop.supportPhone,
            upiId: updatedShop.upiId,
            announcementHi: updatedShop.announcementHi,
            announcementEn: updatedShop.announcementEn,
            timerTitleHi: updatedShop.timerTitleHi,
            timerTitleEn: updatedShop.timerTitleEn,
            timerEndsAt: updatedShop.timerEndsAt,
          },
        },
        { upsert: true }
      ).catch(() => {});
    }

    if (Object.keys(festivalUpdates).length) {
      await StoreSettings.findOneAndUpdate(
        { key: 'default' },
        { $set: festivalUpdates },
        { upsert: true }
      ).catch(() => {});
      _cachedBrandConfig = null;
    }

    const brand = await getBrandConfig();
    invalidatePublicReadCache(updatedShop._id);
    res.json({ settings: mapShopToStoreSettings(updatedShop, updatedShop.villageId, brand) });
  } catch (err) {
    console.error('PUT /api/admin/settings error:', err);
    res.status(500).json({ error: 'Failed to save settings.' });
  }
});

app.post('/api/admin/blocked-numbers', requireAdmin, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone(req.body?.phone || '');
    if (!cleanPhone) {
      return res.status(400).json({ error: 'Please provide a valid 10-digit Indian mobile number.' });
    }
    const reason = req.body?.reason ? String(req.body.reason).trim() : 'Fake / Spam Order';
    const isGlobal = req.admin.role === 'SUPER_ADMIN' && req.body?.global === true;
    const scopeShopId = isGlobal ? null : req.scopedShopId;

    const doc = await BlockedNumber.findOneAndUpdate(
      { shopId: scopeShopId, phone: cleanPhone },
      { shopId: scopeShopId, phone: cleanPhone, reason, blockedAt: new Date() },
      { returnDocument: 'after', upsert: true }
    ).lean();

    res.status(201).json({ blocked: doc });
  } catch (err) {
    console.error('POST /api/admin/blocked-numbers error:', err);
    res.status(500).json({ error: 'Failed to block number.' });
  }
});

app.delete('/api/admin/blocked-numbers/:phone', requireAdmin, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone(req.params.phone || '');
    if (!cleanPhone) return res.status(400).json({ error: 'Invalid phone number.' });
    if (req.admin.role === 'SUPER_ADMIN') {
      await BlockedNumber.deleteMany({ phone: cleanPhone, $or: [{ shopId: null }, { shopId: req.scopedShopId }] });
    } else {
      await BlockedNumber.deleteOne({ shopId: req.scopedShopId, phone: cleanPhone });
    }
    res.json({ unblockedPhone: cleanPhone });
  } catch (err) {
    console.error('DELETE /api/admin/blocked-numbers error:', err);
    res.status(500).json({ error: 'Failed to unblock number.' });
  }
});

// ============================================================================
// 5B. SUPER ADMIN MASTER NETWORK ROUTES (UNLIMITED VILLAGES & SHOPS)
// ============================================================================

app.get('/api/super/overview', requireSuperAdmin, async (req, res) => {
  try {
    const IST_OFFSET_MS = 5.5 * 60 * 60 * 1000;
    const nowIst = new Date(Date.now() + IST_OFFSET_MS);
    const startOfTodayIstInUtc = new Date(
      Date.UTC(nowIst.getUTCFullYear(), nowIst.getUTCMonth(), nowIst.getUTCDate()) - IST_OFFSET_MS
    );
    const startOfMonthIstInUtc = new Date(
      Date.UTC(nowIst.getUTCFullYear(), nowIst.getUTCMonth(), 1) - IST_OFFSET_MS
    );

    const twoHoursAgo = new Date(Date.now() - 2 * 60 * 60 * 1000);
    const [brand, villages, shops, poolRidersRaw, orderAggRes, recentTx] = await Promise.all([
      getBrandConfig(),
      Village.find({}).sort({ sortOrder: 1, nameEn: 1 }).lean(),
      Shop.find({})
        .select('-passwordHash -__v')
        .populate('villageId', 'nameHi nameEn slug isActive')
        .sort({ isDefault: -1, createdAt: -1 })
        .lean(),
      Rider.find({ isPoolRider: true })
        .populate('villageId', 'nameHi nameEn slug')
        .sort({ createdAt: -1 })
        .lean(),
      Order.aggregate([
        {
          $facet: {
            todayAll: [
              { $match: { createdAt: { $gte: startOfTodayIstInUtc } } },
              {
                $group: {
                  _id: null,
                  orders: { $sum: 1 },
                  delivered: { $sum: { $cond: [{ $eq: ['$status', 'Delivered'] }, 1, 0] } },
                  gmv: { $sum: { $cond: [{ $eq: ['$status', 'Delivered'] }, { $ifNull: ['$totalAmount', 0] }, 0] } },
                  platformFees: {
                    $sum: {
                      $cond: [
                        { $or: [{ $eq: ['$platformFeeDeducted', true] }, { $eq: ['$status', 'Delivered'] }] },
                        { $ifNull: ['$platformFee', 0] },
                        0,
                      ],
                    },
                  },
                },
              },
            ],
            monthAll: [
              { $match: { createdAt: { $gte: startOfMonthIstInUtc } } },
              {
                $group: {
                  _id: null,
                  orders: { $sum: 1 },
                  delivered: { $sum: { $cond: [{ $eq: ['$status', 'Delivered'] }, 1, 0] } },
                  gmv: { $sum: { $cond: [{ $eq: ['$status', 'Delivered'] }, { $ifNull: ['$totalAmount', 0] }, 0] } },
                  platformFees: {
                    $sum: {
                      $cond: [
                        { $or: [{ $eq: ['$platformFeeDeducted', true] }, { $eq: ['$status', 'Delivered'] }] },
                        { $ifNull: ['$platformFee', 0] },
                        0,
                      ],
                    },
                  },
                },
              },
            ],
            totalAll: [
              {
                $group: {
                  _id: null,
                  orders: { $sum: 1 },
                  delivered: { $sum: { $cond: [{ $eq: ['$status', 'Delivered'] }, 1, 0] } },
                  gmv: { $sum: { $cond: [{ $eq: ['$status', 'Delivered'] }, { $ifNull: ['$totalAmount', 0] }, 0] } },
                  platformFees: {
                    $sum: {
                      $cond: [
                        { $or: [{ $eq: ['$platformFeeDeducted', true] }, { $eq: ['$status', 'Delivered'] }] },
                        { $ifNull: ['$platformFee', 0] },
                        0,
                      ],
                    },
                  },
                },
              },
            ],
            byShop: [
              {
                $group: {
                  _id: '$shopId',
                  todayOrders: {
                    $sum: { $cond: [{ $gte: ['$createdAt', startOfTodayIstInUtc] }, 1, 0] },
                  },
                  todayDelivered: {
                    $sum: {
                      $cond: [
                        { $and: [{ $gte: ['$createdAt', startOfTodayIstInUtc] }, { $eq: ['$status', 'Delivered'] }] },
                        1,
                        0,
                      ],
                    },
                  },
                  todayFees: {
                    $sum: {
                      $cond: [
                        {
                          $and: [
                            { $gte: ['$createdAt', startOfTodayIstInUtc] },
                            { $or: [{ $eq: ['$platformFeeDeducted', true] }, { $eq: ['$status', 'Delivered'] }] },
                          ],
                        },
                        { $ifNull: ['$platformFee', 0] },
                        0,
                      ],
                    },
                  },
                  totalOrders: { $sum: 1 },
                  deliveredOrders: { $sum: { $cond: [{ $eq: ['$status', 'Delivered'] }, 1, 0] } },
                  totalFees: {
                    $sum: {
                      $cond: [
                        { $or: [{ $eq: ['$platformFeeDeducted', true] }, { $eq: ['$status', 'Delivered'] }] },
                        { $ifNull: ['$platformFee', 0] },
                        0,
                      ],
                    },
                  },
                  websiteCancelledCount: {
                    $sum: {
                      $cond: [
                        { $and: [{ $eq: ['$source', 'Website'] }, { $eq: ['$status', 'Cancelled'] }, { $eq: ['$cancelledBy', 'Admin'] }] },
                        1,
                        0,
                      ],
                    },
                  },
                  staleAcceptedCount: {
                    $sum: {
                      $cond: [
                        {
                          $and: [
                            { $eq: ['$source', 'Website'] },
                            { $in: ['$status', ['Pending', 'Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery']] },
                            { $lte: ['$createdAt', twoHoursAgo] },
                          ],
                        },
                        1,
                        0,
                      ],
                    },
                  },
                  fraudReportCount: {
                    $sum: { $cond: [{ $eq: ['$customerIssueReport.reported', true] }, 1, 0] },
                  },
                },
              },
            ],
          },
        },
      ]),
      WalletTransaction.find({})
        .sort({ createdAt: -1 })
        .limit(40)
        .populate('shopId', 'nameHi nameEn slug')
        .lean(),
    ]);

    const facet = (orderAggRes && orderAggRes[0]) || {};
    const todayStat = (facet.todayAll && facet.todayAll[0]) || { orders: 0, delivered: 0, gmv: 0, platformFees: 0 };
    const monthStat = (facet.monthAll && facet.monthAll[0]) || { orders: 0, delivered: 0, gmv: 0, platformFees: 0 };
    const totalStat = (facet.totalAll && facet.totalAll[0]) || { orders: 0, delivered: 0, gmv: 0, platformFees: 0 };
    const shopStatMap = new Map((facet.byShop || []).map((row) => [String(row._id), row]));

    const villageShopCount = new Map();
    const enrichedShops = shops.map((s) => {
      const vid = s.villageId ? String(s.villageId._id || s.villageId) : '';
      if (vid) villageShopCount.set(vid, (villageShopCount.get(vid) || 0) + 1);
      const st = shopStatMap.get(String(s._id)) || {};
      const walletPaused = isShopWalletPaused(s);
      const lowWallet = (Number(s.platformFeePerOrder || 0) > 0 || (Array.isArray(s.orderFeeBands) && s.orderFeeBands.some((band) => Number(band?.feeAmount || 0) > 0))) && Number(s.walletBalance || 0) <= 50;
      return {
        ...s,
        _id: String(s._id),
        villageId: vid,
        villageNameHi: s.villageId?.nameHi || '',
        villageNameEn: s.villageId?.nameEn || '',
        isWalletPaused: walletPaused,
        isLowWallet: lowWallet,
        stats: {
          todayOrders: st.todayOrders || 0,
          todayDelivered: st.todayDelivered || 0,
          todayFees: st.todayFees || 0,
          totalOrders: st.totalOrders || 0,
          deliveredOrders: st.deliveredOrders || 0,
          totalFees: st.totalFees || 0,
          websiteCancelledCount: st.websiteCancelledCount || 0,
          staleAcceptedCount: st.staleAcceptedCount || 0,
          fraudReportCount: st.fraudReportCount || 0,
        },
      };
    });

    const enrichedVillages = villages.map((v) => ({
      ...v,
      _id: String(v._id),
      shopCount: villageShopCount.get(String(v._id)) || 0,
    }));

    const totalVendorWalletPool = enrichedShops.reduce((sum, s) => sum + Number(s.walletBalance || 0), 0);
    const poolRiders = (poolRidersRaw || []).map((pr) => ({
      ...pr,
      _id: String(pr._id),
      villageId: pr.villageId ? String(pr.villageId._id || pr.villageId) : '',
      villageNameHi: pr.villageId?.nameHi || '',
      villageNameEn: pr.villageId?.nameEn || '',
      isOnline: isRiderEffectivelyOnline(pr),
    }));

    res.json({
      brand,
      poolRiders,
      summary: {
        totalVillages: enrichedVillages.length,
        activeVillages: enrichedVillages.filter((v) => v.isActive).length,
        totalShops: enrichedShops.length,
        approvedShops: enrichedShops.filter((s) => s.isApproved).length,
        openShops: enrichedShops.filter((s) => s.isApproved && s.isOpen && !s.isWalletPaused).length,
        walletPausedShops: enrichedShops.filter((s) => s.isWalletPaused).length,
        lowWalletShops: enrichedShops.filter((s) => s.isLowWallet).length,
        todayOrders: todayStat.orders || 0,
        todayDelivered: todayStat.delivered || 0,
        todayGmv: todayStat.gmv || 0,
        todayPlatformFees: todayStat.platformFees || 0,
        monthOrders: monthStat.orders || 0,
        monthDelivered: monthStat.delivered || 0,
        monthGmv: monthStat.gmv || 0,
        monthPlatformFees: monthStat.platformFees || 0,
        totalOrders: totalStat.orders || 0,
        totalDelivered: totalStat.delivered || 0,
        totalGmv: totalStat.gmv || 0,
        totalPlatformFees: totalStat.platformFees || 0,
        totalVendorWalletPool,
      },
      villages: enrichedVillages,
      shops: enrichedShops,
      recentWalletTransactions: recentTx.map((tx) => ({
        ...tx,
        shopNameHi: tx.shopId?.nameHi || '',
        shopNameEn: tx.shopId?.nameEn || '',
        shopId: tx.shopId ? String(tx.shopId._id || tx.shopId) : '',
      })),
    });
  } catch (err) {
    console.error('GET /api/super/overview error:', err);
    res.status(500).json({ error: 'Failed to load super admin overview.' });
  }
});

function parseVillageCoordinates(raw) {
  const text = String(raw || '').trim();
  if (!text) return { lat: null, lng: null };
  if (/maps\.app\.goo\.gl/i.test(text)) throw new Error('Google Maps के छोटे लिंक (maps.app.goo.gl) के बजाय पूरा Maps link या lat,lng coordinates paste करें।');
  const candidates = [text.match(/@\s*(-?\d+(?:\.\d+)?)\s*,\s*(-?\d+(?:\.\d+)?)/), text.match(/[?&]q=(-?\d+(?:\.\d+)?)\s*,\s*(-?\d+(?:\.\d+)?)/i), text.match(/^\s*(-?\d+(?:\.\d+)?)\s*,\s*(-?\d+(?:\.\d+)?)\s*$/)];
  const match = candidates.find(Boolean);
  if (!match) throw new Error('कृपया Google Maps URL में @lat,lng / ?q=lat,lng या सीधे lat, lng coordinates दें।');
  const lat = Number(match[1]), lng = Number(match[2]);
  if (!Number.isFinite(lat) || !Number.isFinite(lng) || lat < -90 || lat > 90 || lng < -180 || lng > 180) throw new Error('क्षेत्र के latitude/longitude मान्य नहीं हैं।');
  return { lat, lng };
}
function getShopGpsFields(body = {}) {
  const raw = body.coordinates ?? body.mapsUrl ?? body.shopCoordinates ?? '';
  let lat = body.lat, lng = body.lng;
  if (String(raw || '').trim()) ({ lat, lng } = parseVillageCoordinates(raw));
  else if ((lat === '' || lat === undefined || lat === null) && (lng === '' || lng === undefined || lng === null)) {
    return { lat: null, lng: null, gpsAccuracy: null, gpsSource: null };
  }
  lat = Number(lat); lng = Number(lng);
  if (!Number.isFinite(lat) || !Number.isFinite(lng) || lat < -90 || lat > 90 || lng < -180 || lng > 180) throw new Error('दुकान के latitude/longitude मान्य नहीं हैं।');
  const gpsAccuracy = body.gpsAccuracy === '' || body.gpsAccuracy == null ? null : Number(body.gpsAccuracy);
  if (gpsAccuracy !== null && (!Number.isFinite(gpsAccuracy) || gpsAccuracy < 0 || gpsAccuracy > 10)) throw new Error('Live GPS lock की accuracy 10 मीटर या उससे बेहतर होनी चाहिए।');
  const gpsSource = body.gpsSource === 'LIVE_LOCK' && gpsAccuracy !== null ? 'LIVE_LOCK' : 'MANUAL';
  return { lat, lng, gpsAccuracy: gpsSource === 'LIVE_LOCK' ? gpsAccuracy : null, gpsSource };
}

function getVillageGpsFields(body = {}) {
  const raw = body.coordinates ?? body.mapsUrl ?? body.centerCoordinates ?? body.centerLatLng ?? '';
  let lat = body.centerLat, lng = body.centerLng;
  if (String(raw || '').trim()) ({ lat, lng } = parseVillageCoordinates(raw));
  else if ((lat === '' || lat === undefined || lat === null) && (lng === '' || lng === undefined || lng === null)) { lat = null; lng = null; }
  if (lat === null && lng === null) return { centerLat: null, centerLng: null };
  lat = Number(lat); lng = Number(lng);
  if (!Number.isFinite(lat) || !Number.isFinite(lng) || lat < -90 || lat > 90 || lng < -180 || lng > 180) throw new Error('क्षेत्र के latitude/longitude मान्य नहीं हैं।');
  return { centerLat: lat, centerLng: lng };
}

app.post('/api/super/villages', requireSuperAdmin, async (req, res) => {
  try {
    const { nameHi, nameEn, district, pincode, sortOrder, isActive } = req.body || {};
    let gpsFields; try { gpsFields = getVillageGpsFields(req.body || {}); } catch (e) { return res.status(400).json({ error: e.message }); }
    const serviceRadiusKm = req.body?.serviceRadiusKm === undefined || req.body?.serviceRadiusKm === '' ? 4 : Number(req.body.serviceRadiusKm);
    if (!Number.isFinite(serviceRadiusKm) || serviceRadiusKm < 0.5) return res.status(400).json({ error: 'Service radius कम से कम 0.5 km होना चाहिए।' });
    const cleanHi = String(nameHi || '').trim();
    const cleanEn = String(nameEn || '').trim();
    if (!cleanHi || !cleanEn) {
      return res.status(400).json({ error: 'Both Hindi and English village names are required.' });
    }
    const baseSlug = slugifyText(cleanEn, 'village');
    const existingDup = await Village.findOne({
      $or: [
        { slug: baseSlug },
        { nameEn: new RegExp(`^${cleanEn.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}$`, 'i') },
        { nameHi: cleanHi },
      ],
    }).lean();
    if (existingDup) {
      return res.status(400).json({
        error: `यह क्षेत्र (${existingDup.nameHi} / ${existingDup.nameEn}) पहले से लिस्ट में मौजूद है! उसी क्षेत्र में सीधे नई दुकान जोड़ें।`,
      });
    }
    const slug = baseSlug;
    const village = await Village.create({
      nameHi: cleanHi.slice(0, 80),
      nameEn: cleanEn.slice(0, 80),
      slug,
      district: String(district || '').trim().slice(0, 80),
      pincode: String(pincode || '').trim().slice(0, 12),
      ...gpsFields, serviceRadiusKm,
      sortOrder: Number.isFinite(Number(sortOrder)) ? Number(sortOrder) : 10,
      isActive: isActive !== undefined ? Boolean(isActive) : true,
    });
    invalidatePublicReadCache();
    res.status(201).json({ village });
  } catch (err) {
    console.error('POST /api/super/villages error:', err);
    res.status(500).json({ error: 'Failed to create village.' });
  }
});

app.put('/api/super/villages/:id', requireSuperAdmin, validateObjectId, async (req, res) => {
  try {
    const updates = {};
    if (['coordinates','mapsUrl','centerCoordinates','centerLatLng','centerLat','centerLng'].some((k) => req.body[k] !== undefined)) { try { Object.assign(updates, getVillageGpsFields(req.body)); } catch (e) { return res.status(400).json({ error: e.message }); } }
    if (req.body.serviceRadiusKm !== undefined) { const radius = Number(req.body.serviceRadiusKm); if (!Number.isFinite(radius) || radius < 0.5) return res.status(400).json({ error: 'Service radius कम से कम 0.5 km होना चाहिए।' }); updates.serviceRadiusKm = radius; }
    if (req.body.nameHi !== undefined && String(req.body.nameHi).trim()) updates.nameHi = String(req.body.nameHi).trim().slice(0, 80);
    if (req.body.nameEn !== undefined && String(req.body.nameEn).trim()) updates.nameEn = String(req.body.nameEn).trim().slice(0, 80);
    if (req.body.district !== undefined) updates.district = String(req.body.district).trim().slice(0, 80);
    if (req.body.pincode !== undefined) updates.pincode = String(req.body.pincode).trim().slice(0, 12);
    if (req.body.isActive !== undefined) updates.isActive = Boolean(req.body.isActive);
    if (req.body.sortOrder !== undefined && Number.isFinite(Number(req.body.sortOrder))) {
      updates.sortOrder = Number(req.body.sortOrder);
    }
    const village = await Village.findByIdAndUpdate(req.params.id, { $set: updates }, { returnDocument: 'after' }).lean();
    if (!village) return res.status(404).json({ error: 'Village not found.' });
    invalidatePublicReadCache();
    res.json({ village });
  } catch (err) {
    console.error('PUT /api/super/villages/:id error:', err);
    res.status(500).json({ error: 'Failed to update village.' });
  }
});

app.delete('/api/super/villages/:id', requireSuperAdmin, validateObjectId, async (req, res) => {
  try {
    const shopCount = await Shop.countDocuments({ villageId: req.params.id });
    if (shopCount > 0) {
      return res.status(400).json({
        error: `इस क्षेत्र को अभी नहीं हटाया जा सकता: ${shopCount} दुकानें इससे जुड़ी हैं। पहले दुकानों को दूसरे क्षेत्र में स्थानांतरित करें या हटाएँ।`,
      });
    }
    const deleted = await Village.findByIdAndDelete(req.params.id).lean();
    if (!deleted) return res.status(404).json({ error: 'Village not found.' });
    invalidatePublicReadCache();
    res.json({ deletedId: req.params.id });
  } catch (err) {
    console.error('DELETE /api/super/villages/:id error:', err);
    res.status(500).json({ error: 'Failed to delete village.' });
  }
});

app.post('/api/super/shops', requireSuperAdmin, async (req, res) => {
  try {
    const {
      villageId,
      shopType,
      shopBannerUrl,
      nameHi,
      nameEn,
      taglineHi,
      taglineEn,
      ownerName,
      ownerPhone,
      password,
      platformFeePerOrder,
      openingWalletBalance,
      walletMinLimit,
      deliveryCharge,
      freeDeliveryAbove,
      minOrderAmount,
      deliveryRadiusKm,
      deliveryEtaText,
      supportPhone,
      upiId,
      fssaiNumber,
      drugLicenseNumber,
    } = req.body || {};

    if (!villageId || !mongoose.Types.ObjectId.isValid(villageId)) {
      return res.status(400).json({ error: 'Valid villageId is required.' });
    }
    const village = await Village.findById(villageId).lean();
    if (!village) return res.status(404).json({ error: 'Selected village not found.' });

    const cleanHi = String(nameHi || '').trim();
    const cleanEn = String(nameEn || '').trim();
    const cleanPhone = normalizeIndianPhone(String(ownerPhone || ''));
    const rawPwd = String(password || '').trim();

    if (!cleanHi || !cleanEn) {
      return res.status(400).json({ error: 'Both Hindi and English shop names are required.' });
    }
    if (!cleanPhone) {
      return res.status(400).json({ error: 'Valid 10-digit Indian mobile number is required for Vendor Login.' });
    }
    if (rawPwd.length < 4) {
      return res.status(400).json({ error: 'Vendor password must be at least 4 characters.' });
    }
    const minOrderVal = minOrderAmount === undefined ? 0 : Number(minOrderAmount);
    let cleanDeliveryRadiusKm = null;
    if (deliveryRadiusKm !== undefined && deliveryRadiusKm !== null && deliveryRadiusKm !== '') {
      cleanDeliveryRadiusKm = Number(deliveryRadiusKm);
      if (!Number.isFinite(cleanDeliveryRadiusKm) || cleanDeliveryRadiusKm < 0) return res.status(400).json({ error: 'दुकान की अधिकतम दूरी 0 या उससे अधिक रखें।' });
    }
    if (!Number.isFinite(minOrderVal) || minOrderVal < 0) {
      return res.status(400).json({ error: 'Minimum order amount must be zero or greater.' });
    }
    const orderFeeBandsResult = sanitizeOrderFeeBands(req.body?.orderFeeBands);
    if (!orderFeeBandsResult.ok) return res.status(400).json({ error: orderFeeBandsResult.error });

    let shopGpsFields;
    try { shopGpsFields = getShopGpsFields(req.body || {}); } catch (err) { return res.status(400).json({ error: err.message }); }
    for (const key of ['useCustomDistanceDelivery', 'useCustomBillingBands']) {
      if (Object.prototype.hasOwnProperty.call(req.body || {}, key) && typeof req.body[key] !== 'boolean') {
        return res.status(400).json({ error: `${key} true/false होना चाहिए।` });
      }
    }
    const useCustomDistanceDelivery = req.body.useCustomDistanceDelivery === true;
    const useCustomBillingBands = req.body.useCustomBillingBands === true;
    let customDistanceDelivery = null;
    if (useCustomDistanceDelivery && Object.prototype.hasOwnProperty.call(req.body || {}, 'customDistanceDelivery') && req.body.customDistanceDelivery !== null) {
      const distanceChecked = validateAndNormalizeShopDistanceConfig(req.body.customDistanceDelivery);
      if (!distanceChecked.ok) return res.status(400).json({ error: distanceChecked.error });
      customDistanceDelivery = distanceChecked.config;
    } else if (!useCustomDistanceDelivery && req.body?.customDistanceDelivery && typeof req.body.customDistanceDelivery === 'object') {
      customDistanceDelivery = req.body.customDistanceDelivery;
    }
    let customBillingBands = [];
    if (useCustomBillingBands && Object.prototype.hasOwnProperty.call(req.body || {}, 'customBillingBands')) {
      const bandsChecked = validateAndNormalizeShopBillingBands(req.body.customBillingBands);
      if (!bandsChecked.ok) return res.status(400).json({ error: bandsChecked.error });
      customBillingBands = bandsChecked.bands;
    } else if (!useCustomBillingBands && Array.isArray(req.body?.customBillingBands)) {
      customBillingBands = req.body.customBillingBands;
    }
    if (useCustomDistanceDelivery && customDistanceDelivery?.distanceDeliveryEnabled === true &&
        !validGpsPair(shopGpsFields.lat, shopGpsFields.lng)) {
      return res.status(400).json({ error: 'अलग दूरी डिलीवरी चालू करने के लिए दुकान की latitude और longitude लोकेशन पहले सेट करें।' });
    }

    const existsPhone = await Shop.exists({ ownerPhone: cleanPhone });
    if (existsPhone) {
      return res.status(400).json({ error: 'A shop with this Vendor Login phone number already exists.' });
    }

    let baseSlug = slugifyText(`${village.slug}-${cleanEn}`, 'shop');
    let slug = baseSlug;
    let suffix = 2;
    while (await Shop.exists({ slug })) {
      slug = `${baseSlug}-${suffix++}`;
    }

    const openingBal = Number.isFinite(Number(openingWalletBalance)) ? Math.max(0, Math.round(Number(openingWalletBalance))) : 0;
    const feeVal = Number.isFinite(Number(platformFeePerOrder)) ? Math.max(0, Math.round(Number(platformFeePerOrder))) : 5;
    const minLimVal = Number.isFinite(Number(walletMinLimit)) ? Math.round(Number(walletMinLimit)) : 0;
    const resolvedShopType = normalizeShopType(shopType);
    // Only auto-seed food menu if explicitly requested for a FOOD_BAKERY shop (non-food kirana/clothes/medical start clean!)
    const autoSeedMenu =
      req.body.autoSeedMenu === true || (req.body.autoSeedMenu !== false && resolvedShopType === 'FOOD_BAKERY');

    const shop = await Shop.create({
      villageId: village._id,
      shopType: resolvedShopType,
      shopBannerUrl: shopBannerUrl ? String(shopBannerUrl).trim().slice(0, 600) : '',
      nameHi: cleanHi.slice(0, 100),
      nameEn: cleanEn.slice(0, 100),
      slug,
      ...shopGpsFields,
      deliveryRadiusKm: cleanDeliveryRadiusKm,
      taglineHi: String(taglineHi || '').trim().slice(0, 140),
      taglineEn: String(taglineEn || '').trim().slice(0, 140),
      ownerName: String(ownerName || '').trim().slice(0, 80),
      ownerPhone: cleanPhone,
      passwordHash: hashVendorPassword(rawPwd),
      isDefault: false,
      isApproved: true,
      isOpen: true,
      platformFeePerOrder: feeVal,
      useCustomCustomerBilling: req.body.useCustomCustomerBilling === true,
      useCustomDistanceDelivery,
      customDistanceDelivery,
      useCustomBillingBands,
      customBillingBands,
      customDeliveryFee: Math.max(0, Number(req.body.customDeliveryFee) || 0),
      customPlatformFee: Math.max(0, Number(req.body.customPlatformFee) || 0),
      orderFeeBands: orderFeeBandsResult.bands,
      walletBalance: openingBal,
      walletMinLimit: minLimVal,
      deliveryCharge: 0,
      freeDeliveryAbove: 0,
      minOrderAmount: Math.round(minOrderVal),
      packagingCharge:
        req.body.packagingCharge !== undefined && req.body.packagingCharge !== '' && Number.isFinite(Number(req.body.packagingCharge))
          ? Math.max(0, Math.round(Number(req.body.packagingCharge)))
          : null,
      handlingFee:
        req.body.handlingFee !== undefined && req.body.handlingFee !== '' && Number.isFinite(Number(req.body.handlingFee))
          ? Math.max(0, Math.round(Number(req.body.handlingFee)))
          : null,
      smallCartFee:
        req.body.smallCartFee !== undefined && req.body.smallCartFee !== '' && Number.isFinite(Number(req.body.smallCartFee))
          ? Math.max(0, Math.round(Number(req.body.smallCartFee)))
          : null,
      smallCartThreshold:
        req.body.smallCartThreshold !== undefined && req.body.smallCartThreshold !== '' && Number.isFinite(Number(req.body.smallCartThreshold))
          ? Math.max(0, Math.round(Number(req.body.smallCartThreshold)))
          : null,
      deliveryEtaText: String(deliveryEtaText || '20–35 min').trim().slice(0, 40),
      supportPhone: String(supportPhone || cleanPhone).trim(),
      upiId: String(upiId || '').trim(),
      fssaiNumber: String(fssaiNumber || '').trim().slice(0, 30),
      drugLicenseNumber: String(drugLicenseNumber || '').trim().slice(0, 40),
    });

    if (autoSeedMenu && Array.isArray(DEFAULT_MENU_ITEMS) && DEFAULT_MENU_ITEMS.length > 0) {
      await MenuItem.insertMany(DEFAULT_MENU_ITEMS.map((it) => ({ ...it, stockCount: null, shopId: shop._id }))).catch(() => {});
    }

    if (openingBal !== 0) {
      await WalletTransaction.create({
        shopId: shop._id,
        type: 'RECHARGE',
        amount: openingBal,
        balanceAfter: openingBal,
        note: 'Opening wallet balance on onboarding',
        createdBy: 'SUPER_ADMIN',
      });
    }

    const safeShop = shop.toObject();
    delete safeShop.passwordHash;
    invalidatePublicReadCache();
    res.status(201).json({ shop: safeShop });
  } catch (err) {
    if (err.code === 11000) {
      return res.status(400).json({ error: 'Shop with this phone or slug already exists.' });
    }
    console.error('POST /api/super/shops error:', err);
    res.status(500).json({ error: 'Failed to create shop.' });
  }
});

app.put('/api/super/shops/:id', requireSuperAdmin, validateObjectId, async (req, res) => {
  try {
    const existing = await Shop.findById(req.params.id).lean();
    if (!existing) return res.status(404).json({ error: 'Shop not found.' });

    const updates = {};
    if (Object.prototype.hasOwnProperty.call(req.body || {}, 'deliveryRadiusKm')) {
      const rawRadius = req.body.deliveryRadiusKm;
      if (rawRadius === null || rawRadius === '') updates.deliveryRadiusKm = null;
      else { const radius = Number(rawRadius); if (!Number.isFinite(radius) || radius < 0) return res.status(400).json({ error: 'दुकान की अधिकतम दूरी 0 या उससे अधिक रखें।' }); updates.deliveryRadiusKm = radius; }
    }
    if (['lat', 'lng', 'coordinates', 'mapsUrl', 'shopCoordinates', 'gpsAccuracy', 'gpsSource'].some((key) => Object.prototype.hasOwnProperty.call(req.body || {}, key))) {
      try { Object.assign(updates, getShopGpsFields(req.body || {})); } catch (err) { return res.status(400).json({ error: err.message }); }
    }
    if (req.body.villageId && mongoose.Types.ObjectId.isValid(req.body.villageId)) {
      const vExists = await Village.exists({ _id: req.body.villageId });
      if (!vExists) return res.status(404).json({ error: 'Selected village not found.' });
      updates.villageId = req.body.villageId;
    }
    if (req.body.nameHi !== undefined && String(req.body.nameHi).trim()) updates.nameHi = String(req.body.nameHi).trim().slice(0, 100);
    if (req.body.nameEn !== undefined && String(req.body.nameEn).trim()) updates.nameEn = String(req.body.nameEn).trim().slice(0, 100);
    if (req.body.taglineHi !== undefined) updates.taglineHi = String(req.body.taglineHi).trim().slice(0, 140);
    if (req.body.taglineEn !== undefined) updates.taglineEn = String(req.body.taglineEn).trim().slice(0, 140);
    if (req.body.ownerName !== undefined) updates.ownerName = String(req.body.ownerName).trim().slice(0, 80);
    if (req.body.ownerPhone !== undefined && String(req.body.ownerPhone).trim()) {
      const cleanPhone = normalizeIndianPhone(String(req.body.ownerPhone));
      if (!cleanPhone) return res.status(400).json({ error: 'Valid 10-digit Indian mobile number is required.' });
      updates.ownerPhone = cleanPhone;
    }
    if (req.body.newPassword && String(req.body.newPassword).trim().length >= 4) {
      updates.passwordHash = hashVendorPassword(String(req.body.newPassword).trim());
      updates.activeVendorSessionId = crypto.randomBytes(32).toString('hex');
    }
    if (req.body.isApproved !== undefined) updates.isApproved = Boolean(req.body.isApproved);
    if (req.body.isOpen !== undefined) updates.isOpen = Boolean(req.body.isOpen);
    if (req.body.platformFeePerOrder !== undefined && Number.isFinite(Number(req.body.platformFeePerOrder))) {
      updates.platformFeePerOrder = Math.max(0, Math.round(Number(req.body.platformFeePerOrder)));
    }
    if (req.body.useCustomCustomerBilling !== undefined) updates.useCustomCustomerBilling = req.body.useCustomCustomerBilling === true;
    for (const key of ['useCustomDistanceDelivery', 'useCustomBillingBands']) if (Object.prototype.hasOwnProperty.call(req.body || {}, key)) {
      if (typeof req.body[key] !== 'boolean') return res.status(400).json({ error: `${key} true/false होना चाहिए।` });
      updates[key] = req.body[key];
    }
    const resultingUseCustomDistance = updates.useCustomDistanceDelivery !== undefined ? updates.useCustomDistanceDelivery : existing.useCustomDistanceDelivery === true;
    const resultingUseCustomBillingBands = updates.useCustomBillingBands !== undefined ? updates.useCustomBillingBands : existing.useCustomBillingBands === true;
    if (Object.prototype.hasOwnProperty.call(req.body || {}, 'customDistanceDelivery')) {
      if (req.body.customDistanceDelivery === null) updates.customDistanceDelivery = null;
      else if (resultingUseCustomDistance) {
        const distanceChecked = validateAndNormalizeShopDistanceConfig(req.body.customDistanceDelivery);
        if (!distanceChecked.ok) return res.status(400).json({ error: distanceChecked.error });
        updates.customDistanceDelivery = distanceChecked.config;
      } else {
        updates.customDistanceDelivery = req.body.customDistanceDelivery;
      }
    }
    if (Object.prototype.hasOwnProperty.call(req.body || {}, 'customBillingBands')) {
      if (resultingUseCustomBillingBands) {
        const bandsChecked = validateAndNormalizeShopBillingBands(req.body.customBillingBands);
        if (!bandsChecked.ok) return res.status(400).json({ error: bandsChecked.error });
        updates.customBillingBands = bandsChecked.bands;
      } else {
        updates.customBillingBands = req.body.customBillingBands;
      }
    }
    const nextUseCustomDistance = updates.useCustomDistanceDelivery !== undefined ? updates.useCustomDistanceDelivery : existing.useCustomDistanceDelivery === true;
    const nextCustomDistance = updates.customDistanceDelivery !== undefined ? updates.customDistanceDelivery : existing.customDistanceDelivery;
    const nextLat = updates.lat !== undefined ? updates.lat : existing.lat;
    const nextLng = updates.lng !== undefined ? updates.lng : existing.lng;
    if (nextUseCustomDistance && nextCustomDistance?.distanceDeliveryEnabled === true && !validGpsPair(nextLat, nextLng)) {
      return res.status(400).json({ error: 'अलग दूरी डिलीवरी चालू करने के लिए दुकान की latitude और longitude लोकेशन पहले सेट करें।' });
    }
    for (const key of ['customDeliveryFee', 'customPlatformFee']) if (req.body[key] !== undefined) {
      const fee = Number(req.body[key]); if (!Number.isFinite(fee) || fee < 0) return res.status(400).json({ error: 'Custom billing fee शून्य या उससे अधिक होनी चाहिए।' }); updates[key] = Math.round(fee * 100) / 100;
    }
    if (req.body.orderFeeBands !== undefined) {
      const bandsResult = sanitizeOrderFeeBands(req.body.orderFeeBands);
      if (!bandsResult.ok) return res.status(400).json({ error: bandsResult.error });
      updates.orderFeeBands = bandsResult.bands;
    }
    if (req.body.walletMinLimit !== undefined && Number.isFinite(Number(req.body.walletMinLimit))) {
      updates.walletMinLimit = Math.round(Number(req.body.walletMinLimit));
    }
    if (req.body.deliveryCharge !== undefined && Number.isFinite(Number(req.body.deliveryCharge))) {
      updates.deliveryCharge = 0;
    }
    updates.freeDeliveryAbove = 0;
    if (req.body.minOrderAmount !== undefined) {
      const minOrder = Number(req.body.minOrderAmount);
      if (!Number.isFinite(minOrder) || minOrder < 0) {
        return res.status(400).json({ error: 'Minimum order amount must be zero or greater.' });
      }
      updates.minOrderAmount = Math.round(minOrder);
    }
    if (req.body.packagingCharge !== undefined) {
      updates.packagingCharge =
        req.body.packagingCharge === '' || req.body.packagingCharge === null
          ? null
          : Number.isFinite(Number(req.body.packagingCharge))
          ? Math.max(0, Math.round(Number(req.body.packagingCharge)))
          : 0;
    }
    if (req.body.handlingFee !== undefined) {
      updates.handlingFee =
        req.body.handlingFee === '' || req.body.handlingFee === null
          ? null
          : Number.isFinite(Number(req.body.handlingFee))
          ? Math.max(0, Math.round(Number(req.body.handlingFee)))
          : 0;
    }
    if (req.body.smallCartFee !== undefined) {
      updates.smallCartFee =
        req.body.smallCartFee === '' || req.body.smallCartFee === null
          ? null
          : Number.isFinite(Number(req.body.smallCartFee))
          ? Math.max(0, Math.round(Number(req.body.smallCartFee)))
          : 0;
    }
    if (req.body.smallCartThreshold !== undefined) {
      updates.smallCartThreshold =
        req.body.smallCartThreshold === '' || req.body.smallCartThreshold === null
          ? null
          : Number.isFinite(Number(req.body.smallCartThreshold))
          ? Math.max(0, Math.round(Number(req.body.smallCartThreshold)))
          : 0;
    }
    if (req.body.shopType !== undefined) updates.shopType = normalizeShopType(req.body.shopType);
    if (req.body.shopBannerUrl !== undefined) updates.shopBannerUrl = String(req.body.shopBannerUrl || '').trim().slice(0, 600);
    if (req.body.fssaiNumber !== undefined) updates.fssaiNumber = String(req.body.fssaiNumber).trim().slice(0, 30);
    if (req.body.drugLicenseNumber !== undefined) updates.drugLicenseNumber = String(req.body.drugLicenseNumber).trim().slice(0, 40);
    if (req.body.isDefault === true) {
      await Shop.updateMany({ _id: { $ne: req.params.id } }, { $set: { isDefault: false } });
      updates.isDefault = true;
      _cachedDefaultShopId = req.params.id;
    }

    const updated = await Shop.findByIdAndUpdate(req.params.id, { $set: updates }, { returnDocument: 'after' })
      .select('-passwordHash -__v')
      .populate('villageId', 'nameHi nameEn slug')
      .lean();
    invalidatePublicReadCache();
    res.json({ shop: updated });
  } catch (err) {
    if (err.code === 11000) return res.status(400).json({ error: 'Phone number already assigned to another shop.' });
    console.error('PUT /api/super/shops/:id error:', err);
    res.status(500).json({ error: 'Failed to update shop.' });
  }
});

app.delete('/api/super/shops/:id', requireSuperAdmin, validateObjectId, async (req, res) => {
  try {
    const shop = await Shop.findById(req.params.id).lean();
    if (!shop) return res.status(404).json({ error: 'Shop not found.' });
    if (shop.isDefault) {
      return res.status(400).json({ error: 'Default flagship shop cannot be deleted.' });
    }
    const orderCount = await Order.countDocuments({ shopId: shop._id });
    if (orderCount > 0) {
      return res.status(400).json({
        error: `Shop has ${orderCount} order record(s). Please Suspend it instead of deleting to preserve accounting history.`,
      });
    }
    await Promise.all([
      MenuItem.deleteMany({ shopId: shop._id }),
      Coupon.deleteMany({ shopId: shop._id }),
      Rider.deleteMany({ shopId: shop._id }),
      Expense.deleteMany({ shopId: shop._id }),
      BlockedNumber.deleteMany({ shopId: shop._id }),
      WalletTransaction.deleteMany({ shopId: shop._id }),
      Shop.deleteOne({ _id: shop._id }),
    ]);
    invalidatePublicReadCache();
    res.json({ deletedId: req.params.id });
  } catch (err) {
    console.error('DELETE /api/super/shops/:id error:', err);
    res.status(500).json({ error: 'Failed to delete shop.' });
  }
});

app.post('/api/super/shops/:id/wallet', requireSuperAdmin, validateObjectId, async (req, res) => {
  try {
    const { amount, type, targetBalance, utrReference, note } = req.body || {};
    let txType = type === 'ADJUSTMENT' ? 'ADJUSTMENT' : 'RECHARGE';
    let numAmt = Math.round(Number(amount));
    let updatedShop = null;

    if (type === 'SET_BALANCE' || (targetBalance !== undefined && targetBalance !== null && targetBalance !== '')) {
      const targetVal = Math.round(Number(targetBalance !== undefined ? targetBalance : amount));
      if (!Number.isFinite(targetVal) || Math.abs(targetVal) > 500000) {
        return res.status(400).json({ error: 'Valid target wallet balance is required.' });
      }
      const prevShop = await Shop.findByIdAndUpdate(
        req.params.id,
        { $set: { walletBalance: targetVal } },
        { returnDocument: 'before' }
      )
        .select('-passwordHash -__v')
        .lean();
      if (!prevShop) return res.status(404).json({ error: 'Shop not found.' });
      const curBal = Number(prevShop.walletBalance || 0);
      numAmt = targetVal - curBal;
      updatedShop = { ...prevShop, walletBalance: targetVal };
      if (numAmt === 0) {
        return res.status(200).json({
          unchanged: true,
          shop: {
            ...updatedShop,
            isWalletPaused: isShopWalletPaused(updatedShop),
          },
          transaction: null,
        });
      }
      txType = 'ADJUSTMENT';
    } else {
      if (!Number.isFinite(numAmt) || numAmt === 0 || Math.abs(numAmt) > 500000) {
        return res.status(400).json({ error: 'Valid non-zero recharge/adjustment amount is required.' });
      }
      if (txType === 'RECHARGE' && numAmt < 0) {
        return res.status(400).json({ error: 'Recharge amount must be positive. Use ADJUSTMENT for deductions.' });
      }
      updatedShop = await Shop.findByIdAndUpdate(
        req.params.id,
        { $inc: { walletBalance: numAmt } },
        { returnDocument: 'after' }
      )
        .select('-passwordHash -__v')
        .lean();
      if (!updatedShop) return res.status(404).json({ error: 'Shop not found.' });
    }

    const tx = await WalletTransaction.create({
      shopId: updatedShop._id,
      type: txType,
      amount: numAmt,
      balanceAfter: updatedShop.walletBalance,
      utrReference: String(utrReference || '').trim().slice(0, 80),
      note: String(note || (txType === 'RECHARGE' ? 'Wallet recharged by Super Admin' : 'Manual wallet adjustment')).trim().slice(0, 200),
      createdBy: 'SUPER_ADMIN',
    });

    invalidatePublicReadCache(updatedShop._id);
    res.status(201).json({
      shop: {
        ...updatedShop,
        isWalletPaused: isShopWalletPaused(updatedShop),
      },
      transaction: tx,
    });
  } catch (err) {
    console.error('POST /api/super/shops/:id/wallet error:', err);
    res.status(500).json({ error: 'Failed to update shop wallet.' });
  }
});

app.get('/api/super/shops/:id/wallet', requireSuperAdmin, validateObjectId, async (req, res) => {
  try {
    const [shop, transactions] = await Promise.all([
      Shop.findById(req.params.id).select('-passwordHash -__v').populate('villageId', 'nameHi nameEn').lean(),
      WalletTransaction.find({ shopId: req.params.id }).sort({ createdAt: -1 }).limit(100).lean(),
    ]);
    if (!shop) return res.status(404).json({ error: 'Shop not found.' });
    res.json({
      shop: { ...shop, isWalletPaused: isShopWalletPaused(shop) },
      transactions,
    });
  } catch (err) {
    console.error('GET /api/super/shops/:id/wallet error:', err);
    res.status(500).json({ error: 'Failed to load shop wallet ledger.' });
  }
});

// ============================================================================
// 5A. WEB PUSH NOTIFICATIONS + 4-LOCK ANTI-CHEAT UNREACHABLE CUSTOMER SYSTEM
// ============================================================================

const pushSubLimiter = createRateLimiter({
  max: 30,
  windowMs: 10 * 60 * 1000,
  errorMessage: 'Too many notification requests. Please wait a moment.',
});

const pushBroadcastLimiter = createRateLimiter({
  max: 8,
  windowMs: 15 * 60 * 1000,
  errorMessage: 'बहुत जल्दी-जल्दी नोटिफिकेशन भेजे जा रहे हैं। कृपया कुछ मिनट रुकें।',
});

// --- SUPER ADMIN DYNAMIC PLATFORM BRANDING & CENTRAL ZONE RIDER POOL ---

function sanitizeAdCampaignInput(body = {}) {
  const type = String(body.type || '').toUpperCase();
  if (!['BANNER', 'SPONSORED_PRODUCT'].includes(type)) return { ok: false, error: 'विज्ञापन का प्रकार चुनें।' };
  const title = String(body.title || '').trim().slice(0, 100);
  if (!title) return { ok: false, error: 'विज्ञापन का नाम भरें।' };
  const feeAmount = Number(body.feeAmount);
  const sortOrder = Number(body.sortOrder || 0);
  if (!Number.isFinite(feeAmount) || feeAmount < 0 || feeAmount > 1000000) return { ok: false, error: 'विज्ञापन फीस ₹0 से ₹10,00,000 के बीच रखें।' };
  if (!Number.isFinite(sortOrder) || sortOrder < 0 || sortOrder > 1000000) return { ok: false, error: 'विज्ञापन क्रम अमान्य है।' };
  const startAt = new Date(body.startAt);
  const endAt = new Date(body.endAt);
  if (Number.isNaN(startAt.getTime()) || Number.isNaN(endAt.getTime()) || endAt <= startAt) {
    return { ok: false, error: 'शुरुआत और समाप्ति की सही तारीख/समय चुनें।' };
  }
  const isActive = body.isActive !== false;
  if (type === 'BANNER') {
    const linkType = String(body.linkType || '').toUpperCase();
    if (!['SHOP', 'PRODUCT'].includes(linkType)) return { ok: false, error: 'बैनर का दुकान या उत्पाद लिंक चुनें।' };
    const imageUrl = String(body.imageUrl || '').trim();
    const cfg = getCloudinaryConfig();
    let parsedUrl = null;
    try { parsedUrl = new URL(imageUrl); } catch (_) {}
    const imagePath = parsedUrl?.pathname || '';
    if (!cfg.configured || !parsedUrl || parsedUrl.protocol !== 'https:' || parsedUrl.hostname !== 'res.cloudinary.com' || !imagePath.includes(`/${cfg.cloudName}/image/upload/`) || !imagePath.includes('/gaonrasoi/ads/')) {
      return { ok: false, error: 'बैनर के लिए Ads Manager से crop/upload की गई सुरक्षित फोटो चुनें।' };
    }
    if (linkType === 'SHOP' && !mongoose.Types.ObjectId.isValid(String(body.linkedShopId || ''))) return { ok: false, error: 'लिंक करने के लिए दुकान चुनें।' };
    if (linkType === 'PRODUCT' && !mongoose.Types.ObjectId.isValid(String(body.linkedProductId || ''))) return { ok: false, error: 'लिंक करने के लिए उत्पाद चुनें।' };
    return { ok: true, type, title, feeAmount: Math.round(feeAmount), sortOrder: Math.round(sortOrder), startAt, endAt, isActive, imageUrl, linkType, linkedShopId: body.linkedShopId || '', linkedProductId: body.linkedProductId || '' };
  }
  if (!mongoose.Types.ObjectId.isValid(String(body.linkedProductId || ''))) return { ok: false, error: 'Sponsored उत्पाद चुनें।' };
  return { ok: true, type, title, feeAmount: Math.round(feeAmount), sortOrder: Math.round(sortOrder), startAt, endAt, isActive, imageUrl: '', linkType: 'PRODUCT', linkedShopId: '', linkedProductId: body.linkedProductId };
}

async function resolveAdOwnerAndTarget(input, session = null) {
  let product = null;
  let linkedShop = null;
  let ownerShop = null;
  if (input.type === 'BANNER' && input.linkType === 'SHOP') {
    linkedShop = await Shop.findById(input.linkedShopId).session(session).lean();
    ownerShop = linkedShop;
  } else {
    product = await MenuItem.findById(input.linkedProductId).session(session).lean();
    if (!product) return { ok: false, error: 'चुना हुआ उत्पाद अब उपलब्ध नहीं है।' };
    ownerShop = product.shopId ? await Shop.findById(product.shopId).session(session).lean() : null;
    if (input.type === 'BANNER' && input.linkType === 'PRODUCT') linkedShop = ownerShop;
  }
  if (!ownerShop || !ownerShop.isApproved) return { ok: false, error: 'इस विज्ञापन से जुड़ी दुकान उपलब्ध/स्वीकृत नहीं है।' };
  if (input.type === 'BANNER' && input.linkType === 'SHOP' && (!linkedShop || !linkedShop.isApproved)) return { ok: false, error: 'लिंक की गई दुकान उपलब्ध नहीं है।' };
  return { ok: true, ownerShop, linkedShop, product };
}

async function debitAdCampaignFee({ ownerShopId, campaignId, feeAmount, session }) {
  const fee = Math.max(0, Math.round(Number(feeAmount) || 0));
  if (!fee) return null;
  const walletShop = await Shop.findOneAndUpdate(
    { _id: ownerShopId, walletBalance: { $gte: fee } },
    { $inc: { walletBalance: -fee, totalAdFeesPaid: fee } },
    { returnDocument: 'after', session }
  ).lean();
  if (!walletShop) {
    const err = new Error('दुकान के prepaid wallet में इस campaign की fee के लिए पर्याप्त balance नहीं है। पहले wallet recharge करें।');
    err.code = 'AD_WALLET_INSUFFICIENT';
    err.status = 400;
    throw err;
  }
  await WalletTransaction.create([{
    shopId: ownerShopId,
    type: 'AD_FEE',
    amount: -fee,
    balanceAfter: walletShop.walletBalance,
    adCampaignId: campaignId || null,
    note: `Advertisement campaign fee ₹${fee}`,
    createdBy: 'SUPER_ADMIN',
  }], { session });
  return walletShop.walletBalance;
}

app.get('/api/ads/active', async (req, res) => {
  try {
    const now = new Date();
    const [settings, campaigns] = await Promise.all([
      StoreSettings.findOne({ key: 'default' }).select('adBannerHeight adSlideSeconds').lean(),
      AdCampaign.find({ type: 'BANNER', isActive: true, isArchived: false, startAt: { $lte: now }, endAt: { $gt: now } })
        .sort({ sortOrder: 1, createdAt: 1 })
        .populate('ownerShopId', 'isApproved')
        .populate('linkedShopId', 'nameHi nameEn slug isApproved')
        .populate('linkedProductId', 'nameHi nameEn shopId')
        .lean(),
    ]);
    const banners = campaigns.filter((ad) => ad.ownerShopId?.isApproved && (ad.linkType !== 'SHOP' || ad.linkedShopId?.isApproved) && (ad.linkType !== 'PRODUCT' || ad.linkedProductId)).map((ad) => ({
      _id: String(ad._id), title: ad.title, imageUrl: ad.imageUrl, linkType: ad.linkType,
      linkedShopId: ad.linkedShopId ? String(ad.linkedShopId._id) : ad.linkedProductId?.shopId ? String(ad.linkedProductId.shopId) : '',
      linkedProductId: ad.linkedProductId ? String(ad.linkedProductId._id) : '',
      linkedShop: ad.linkedShopId ? { _id: String(ad.linkedShopId._id), nameHi: ad.linkedShopId.nameHi, nameEn: ad.linkedShopId.nameEn, slug: ad.linkedShopId.slug } : null,
      productShopId: ad.linkedProductId?.shopId ? String(ad.linkedProductId.shopId) : '',
      startAt: ad.startAt, endAt: ad.endAt,
    }));
    res.setHeader('Cache-Control', 'no-store');
    res.json({ banners, settings: { bannerHeight: Math.max(60, Math.min(400, Number(settings?.adBannerHeight || 130))), slideSeconds: Math.max(2, Math.min(30, Number(settings?.adSlideSeconds || 5))) }, serverNow: now.toISOString() });
  } catch (err) {
    console.error('GET /api/ads/active error:', err);
    res.status(500).json({ error: 'विज्ञापन लोड नहीं हो सके।' });
  }
});

const adEventLimiter = createRateLimiter({ max: 300, windowMs: 15 * 60 * 1000, errorMessage: 'विज्ञापन इवेंट सीमा पूरी हुई; थोड़ी देर बाद कोशिश करें।' });
app.post('/api/ads/:id/event', adEventLimiter, validateObjectId, async (req, res) => {
  try {
    const event = String(req.body?.event || '').toLowerCase();
    if (!['view', 'click'].includes(event)) return res.status(400).json({ error: 'अमान्य विज्ञापन event.' });
    const now = new Date();
    const updated = await AdCampaign.findOneAndUpdate(
      { _id: req.params.id, isActive: true, isArchived: false, startAt: { $lte: now }, endAt: { $gt: now } },
      { $inc: event === 'view' ? { views: 1 } : { clicks: 1 } },
      { returnDocument: 'after' }
    ).select('_id').lean();
    if (!updated) return res.status(404).json({ error: 'विज्ञापन अब सक्रिय नहीं है।' });
    res.json({ ok: true });
  } catch (err) {
    console.error('POST /api/ads/:id/event error:', err);
    res.status(500).json({ error: 'विज्ञापन आँकड़े सेव नहीं हो सके।' });
  }
});

app.get('/api/super/ads', requireSuperAdmin, async (req, res) => {
  try {
    const campaigns = await AdCampaign.find({ isArchived: false })
      .sort({ type: 1, sortOrder: 1, createdAt: -1 })
      .populate('ownerShopId', 'nameHi nameEn walletBalance')
      .populate('linkedShopId', 'nameHi nameEn slug')
      .populate('linkedProductId', 'nameHi nameEn sellingPrice')
      .lean();
    const settings = await StoreSettings.findOne({ key: 'default' }).select('adBannerHeight adSlideSeconds').lean();
    res.json({ campaigns, settings: { bannerHeight: Number(settings?.adBannerHeight || 130), slideSeconds: Number(settings?.adSlideSeconds || 5) } });
  } catch (err) {
    console.error('GET /api/super/ads error:', err);
    res.status(500).json({ error: 'Ads Manager डेटा लोड नहीं हुआ।' });
  }
});

app.get('/api/super/ads/products', requireSuperAdmin, async (req, res) => {
  try {
    const shopId = String(req.query.shopId || '');
    if (!mongoose.Types.ObjectId.isValid(shopId)) return res.status(400).json({ error: 'दुकान चुनें।' });
    const shop = await Shop.findOne({ _id: shopId, isApproved: true }).select('_id').lean();
    if (!shop) return res.status(404).json({ error: 'दुकान उपलब्ध नहीं है।' });
    const products = await MenuItem.find({ shopId: shop._id }).select('_id nameHi nameEn sellingPrice inStock stockCount').sort({ nameHi: 1 }).lean();
    res.json({ products: products.map((p) => ({ ...p, _id: String(p._id) })) });
  } catch (err) {
    console.error('GET /api/super/ads/products error:', err);
    res.status(500).json({ error: 'दुकान के उत्पाद लोड नहीं हुए।' });
  }
});

app.put('/api/super/ads/settings', requireSuperAdmin, async (req, res) => {
  try {
    const bannerHeight = Number(req.body?.bannerHeight);
    const slideSeconds = Number(req.body?.slideSeconds);
    if (!Number.isInteger(bannerHeight) || bannerHeight < 60 || bannerHeight > 400 || !Number.isInteger(slideSeconds) || slideSeconds < 2 || slideSeconds > 30) {
      return res.status(400).json({ error: 'ऊँचाई 60–400 px और slide समय 2–30 सेकंड के बीच पूर्ण संख्या रखें।' });
    }
    const saved = await StoreSettings.findOneAndUpdate(
      { key: 'default' },
      { $set: { adBannerHeight: bannerHeight, adSlideSeconds: slideSeconds } },
      { upsert: true, returnDocument: 'after', runValidators: true }
    ).select('adBannerHeight adSlideSeconds').lean();
    res.json({ ok: true, settings: { bannerHeight: saved.adBannerHeight, slideSeconds: saved.adSlideSeconds } });
  } catch (err) {
    console.error('PUT /api/super/ads/settings error:', err);
    res.status(500).json({ error: 'विज्ञापन display सेटिंग सेव नहीं हुई।' });
  }
});

app.post('/api/super/ads/upload', requireSuperAdmin, async (req, res) => {
  try {
    const cfg = getCloudinaryConfig();
    if (!cfg.configured) return res.status(503).json({ code: 'MEDIA_NOT_CONFIGURED', error: 'बैनर अपलोड के लिए Cloudinary सेटिंग उपलब्ध नहीं है।' });
    if (!checkMediaSignRateLimit('super-ads')) return res.status(429).json({ error: 'कई फोटो अपलोड हुए हैं; कुछ मिनट रुकें।' });
    const raw = String(req.body?.dataUrl || '').trim();
    const match = raw.match(/^data:image\/(webp|jpeg|jpg);base64,([A-Za-z0-9+/=\s]+)$/i);
    if (!match) return res.status(400).json({ error: 'Crop की हुई WebP/JPEG फोटो अपलोड करें।' });
    const b64 = match[2].replace(/\s+/g, '');
    const buf = Buffer.from(b64, 'base64');
    if (buf.length < 64 || buf.length > 1024 * 1024) return res.status(413).json({ error: 'बैनर फोटो अधिकतम 1 MB की होनी चाहिए।' });
    const isWebp = buf.length >= 12 && buf.toString('ascii', 0, 4) === 'RIFF' && buf.toString('ascii', 8, 12) === 'WEBP';
    const isJpeg = buf.length >= 3 && buf[0] === 0xff && buf[1] === 0xd8 && buf[2] === 0xff;
    if (!isWebp && !isJpeg) return res.status(400).json({ error: 'बैनर फ़ाइल WebP/JPEG सत्यापन में विफल हुई।' });
    const timestamp = Math.floor(Date.now() / 1000);
    const folder = 'gaonrasoi/ads';
    const publicId = `banner_${timestamp}_${crypto.randomBytes(6).toString('hex')}`;
    const signature = signCloudinaryParams({ folder, public_id: publicId, timestamp }, cfg.apiSecret);
    const formBody = new URLSearchParams({ file: `data:image/${isWebp ? 'webp' : 'jpeg'};base64,${b64}`, api_key: cfg.apiKey, timestamp: String(timestamp), folder, public_id: publicId, signature });
    const cldRes = await fetch(`https://api.cloudinary.com/v1_1/${encodeURIComponent(cfg.cloudName)}/image/upload`, { method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' }, body: formBody.toString() });
    const cldJson = await cldRes.json().catch(() => ({}));
    if (!cldRes.ok || !cldJson.secure_url) return res.status(502).json({ error: cldJson?.error?.message || 'Cloudinary upload विफल हुआ।' });
    res.json({ ok: true, secure_url: cldJson.secure_url, bytes: Number(cldJson.bytes || buf.length) });
  } catch (err) {
    console.error('POST /api/super/ads/upload error:', err);
    res.status(500).json({ error: 'बैनर फोटो अपलोड नहीं हुई।' });
  }
});

app.post('/api/super/ads/cleanup-orphan', requireSuperAdmin, async (req, res) => {
  try {
    const imageUrl = String(req.body?.imageUrl || '');
    const cfg = getCloudinaryConfig();
    if (!cfg.configured) return res.json({ cleaned: false });
    const parsed = new URL(imageUrl);
    if (parsed.protocol !== 'https:' || parsed.hostname !== 'res.cloudinary.com' || !parsed.pathname.includes(`/${cfg.cloudName}/image/upload/`) || !parsed.pathname.includes('/gaonrasoi/ads/')) return res.status(400).json({ error: 'अमान्य Ads photo URL.' });
    const marker = `/${cfg.cloudName}/image/upload/`;
    let rest = decodeURIComponent(parsed.pathname.slice(parsed.pathname.indexOf(marker) + marker.length));
    const adsIndex = rest.indexOf('gaonrasoi/ads/');
    if (adsIndex < 0) return res.status(400).json({ error: 'अमान्य Ads photo folder.' });
    rest = rest.slice(adsIndex).replace(/\.[A-Za-z0-9]{2,5}$/, '');
    rest = rest.split('/').filter((part) => !/^v\d+$/.test(part)).join('/');
    const stillUsed = await AdCampaign.exists({ imageUrl: { $regex: escapeRegExpStr(rest) } });
    if (!stillUsed) await destroyCloudinaryPublicId(rest, cfg);
    res.json({ cleaned: !stillUsed });
  } catch (err) {
    res.status(500).json({ error: 'अप्रयुक्त फोटो साफ़ नहीं हुई।' });
  }
});

app.post('/api/super/ads', requireSuperAdmin, async (req, res) => {
  const parsed = sanitizeAdCampaignInput(req.body || {});
  if (!parsed.ok) return res.status(400).json({ error: parsed.error });
  const requestKey = String(req.body?.requestKey || '').trim();
  if (!/^[a-zA-Z0-9_-]{8,100}$/.test(requestKey)) return res.status(400).json({ error: 'अनुरोध पहचान अमान्य है; कृपया फिर सेव करें।' });
  const duplicate = await AdCampaign.findOne({ requestKey }).populate('ownerShopId', 'nameHi nameEn walletBalance').lean();
  if (duplicate) return res.status(200).json({ campaign: duplicate, duplicatePrevented: true });
  const resolved = await resolveAdOwnerAndTarget(parsed);
  if (!resolved.ok) return res.status(400).json({ error: resolved.error });
  const session = await mongoose.startSession();
  let created = null;
  try {
    await session.withTransaction(async () => {
      const freshResolved = await resolveAdOwnerAndTarget(parsed, session);
      if (!freshResolved.ok) { const e = new Error(freshResolved.error); e.status = 400; throw e; }
      const campaign = new AdCampaign({
        requestKey,
        type: parsed.type, title: parsed.title, imageUrl: parsed.imageUrl,
        ownerShopId: freshResolved.ownerShop._id,
        linkType: parsed.linkType,
        linkedShopId: parsed.type === 'BANNER' && parsed.linkType === 'SHOP' ? freshResolved.linkedShop._id : parsed.type === 'BANNER' ? freshResolved.ownerShop._id : null,
        linkedProductId: parsed.linkType === 'PRODUCT' ? freshResolved.product._id : parsed.type === 'SPONSORED_PRODUCT' ? freshResolved.product._id : null,
        startAt: parsed.startAt, endAt: parsed.endAt, sortOrder: parsed.sortOrder,
        feeAmount: parsed.feeAmount, isActive: parsed.isActive, isArchived: false,
      });
      await campaign.save({ session });
      if (parsed.isActive && parsed.feeAmount > 0) {
        const balanceAfter = await debitAdCampaignFee({ ownerShopId: freshResolved.ownerShop._id, campaignId: campaign._id, feeAmount: parsed.feeAmount, session });
        campaign.chargedAmount = parsed.feeAmount;
        campaign.feeChargedAt = new Date();
        await campaign.save({ session });
        created = { campaign, balanceAfter };
      } else created = { campaign, balanceAfter: null };
    });
    invalidatePublicReadCache();
    const out = await AdCampaign.findById(created.campaign._id).populate('ownerShopId', 'nameHi nameEn walletBalance').populate('linkedShopId', 'nameHi nameEn slug').populate('linkedProductId', 'nameHi nameEn sellingPrice').lean();
    res.status(201).json({ campaign: out, balanceAfter: created.balanceAfter });
  } catch (err) {
    if (err.code === 11000) {
      const duplicate = await AdCampaign.findOne({ requestKey }).populate('ownerShopId', 'nameHi nameEn walletBalance').lean().catch(() => null);
      if (duplicate) {
        return res.status(200).json({ campaign: duplicate, duplicatePrevented: true });
      }
    }
    console.error('POST /api/super/ads error:', err);
    res.status(err.status || (err.code === 'AD_WALLET_INSUFFICIENT' ? 400 : 500)).json({ error: err.message || 'विज्ञापन सेव नहीं हुआ।', code: err.code || '' });
  } finally { if (session.inTransaction()) await session.abortTransaction().catch(() => {}); await session.endSession(); }
});

app.put('/api/super/ads/:id', requireSuperAdmin, validateObjectId, async (req, res) => {
  const parsed = sanitizeAdCampaignInput(req.body || {});
  if (!parsed.ok) return res.status(400).json({ error: parsed.error });
  const session = await mongoose.startSession();
  let campaignId = req.params.id;
  try {
    await session.withTransaction(async () => {
      const existing = await AdCampaign.findById(campaignId).session(session);
      if (!existing || existing.isArchived) { const e = new Error('विज्ञापन नहीं मिला।'); e.status = 404; throw e; }
      const resolved = await resolveAdOwnerAndTarget(parsed, session);
      if (!resolved.ok) { const e = new Error(resolved.error); e.status = 400; throw e; }
      const desiredLinkedShopId = parsed.type === 'BANNER' ? String((parsed.linkType === 'SHOP' ? resolved.linkedShop : resolved.ownerShop)?._id || '') : '';
      const desiredLinkedProductId = parsed.linkType === 'PRODUCT' ? String(resolved.product?._id || '') : '';
      const sameTarget = String(existing.ownerShopId) === String(resolved.ownerShop._id) && String(existing.linkedProductId || '') === desiredLinkedProductId && String(existing.linkedShopId || '') === desiredLinkedShopId;
      if (existing.chargedAmount > 0 && (!sameTarget || parsed.feeAmount !== existing.feeAmount)) {
        const e = new Error('फीस कट चुके campaign में दुकान/उत्पाद या fee नहीं बदली जा सकती। बदलाव के लिए नया campaign बनाएँ।'); e.status = 400; throw e;
      }
      const shouldCharge = parsed.isActive && parsed.feeAmount > 0 && Number(existing.chargedAmount || 0) === 0;
      existing.type = parsed.type; existing.title = parsed.title; existing.imageUrl = parsed.imageUrl;
      existing.ownerShopId = resolved.ownerShop._id; existing.linkType = parsed.linkType;
      existing.linkedShopId = parsed.type === 'BANNER' && parsed.linkType === 'SHOP' ? resolved.linkedShop._id : parsed.type === 'BANNER' ? resolved.ownerShop._id : null;
      existing.linkedProductId = parsed.linkType === 'PRODUCT' ? resolved.product._id : parsed.type === 'SPONSORED_PRODUCT' ? resolved.product._id : null;
      existing.startAt = parsed.startAt; existing.endAt = parsed.endAt; existing.sortOrder = parsed.sortOrder;
      existing.feeAmount = parsed.feeAmount; existing.isActive = parsed.isActive;
      if (shouldCharge) {
        const balanceAfter = await debitAdCampaignFee({ ownerShopId: resolved.ownerShop._id, campaignId: existing._id, feeAmount: parsed.feeAmount, session });
        existing.chargedAmount = parsed.feeAmount; existing.feeChargedAt = new Date();
        existing._balanceAfter = balanceAfter;
      }
      await existing.save({ session });
    });
    invalidatePublicReadCache();
    const out = await AdCampaign.findById(campaignId).populate('ownerShopId', 'nameHi nameEn walletBalance').populate('linkedShopId', 'nameHi nameEn slug').populate('linkedProductId', 'nameHi nameEn sellingPrice').lean();
    res.json({ campaign: out });
  } catch (err) {
    console.error('PUT /api/super/ads/:id error:', err);
    res.status(err.status || (err.code === 'AD_WALLET_INSUFFICIENT' ? 400 : 500)).json({ error: err.message || 'विज्ञापन अपडेट नहीं हुआ।', code: err.code || '' });
  } finally { await session.endSession(); }
});

app.delete('/api/super/ads/:id', requireSuperAdmin, validateObjectId, async (req, res) => {
  try {
    const campaign = await AdCampaign.findByIdAndUpdate(req.params.id, { $set: { isActive: false, isArchived: true } }, { returnDocument: 'after' }).lean();
    if (!campaign) return res.status(404).json({ error: 'विज्ञापन नहीं मिला।' });
    invalidatePublicReadCache();
    res.json({ ok: true, archived: true, chargedAmount: campaign.chargedAmount || 0, refund: 0 });
  } catch (err) {
    console.error('DELETE /api/super/ads/:id error:', err);
    res.status(500).json({ error: 'विज्ञापन archive नहीं हुआ।' });
  }
});

app.get('/api/super/billing', requireSuperAdmin, async (req, res) => {
  try {
    const doc = await StoreSettings.findOne({ key: 'default' }).select('billingBands gstEnabled').lean();
    res.json({ billingBands: Array.isArray(doc?.billingBands) ? doc.billingBands : [], gstEnabled: doc?.gstEnabled === true });
  } catch (err) { res.status(500).json({ error: 'Could not load billing bands.' }); }
});

app.put('/api/super/billing', requireSuperAdmin, async (req, res) => {
  try {
    const checked = validateBillingBands(req.body?.billingBands);
    if (!checked.ok) return res.status(400).json({ error: checked.error });
    const setFields = { billingBands: checked.bands };
    if (Object.prototype.hasOwnProperty.call(req.body || {}, 'gstEnabled')) {
      if (typeof req.body.gstEnabled !== 'boolean') return res.status(400).json({ error: 'gstEnabled true/false होना चाहिए।' });
      setFields.gstEnabled = req.body.gstEnabled;
    }
    const saved = await StoreSettings.findOneAndUpdate({ key: 'default' }, { $set: setFields }, { upsert: true, runValidators: true, returnDocument: 'after' }).lean();
    _cachedBrandConfig = null;
    invalidatePublicReadCache();
    res.json({ ok: true, billingBands: checked.bands, gstEnabled: saved?.gstEnabled === true });
  } catch (err) {
    console.error('PUT /api/super/billing error:', err);
    res.status(500).json({ error: 'Could not save billing bands.' });
  }
});

function validateDistanceConfig(body = {}) {
  const numericFields = {
    roadFactor: [1, 3], basePetrolPrice: [0, Infinity], currentPetrolPrice: [0, Infinity],
    bikeMileageKmPerL: [1, Infinity], rainNightSurgeAmount: [0, Infinity],
  };
  const out = {};
  for (const [key, [min, max]] of Object.entries(numericFields)) {
    if (!Object.prototype.hasOwnProperty.call(body, key)) continue;
    const raw = body[key];
    if (raw === null || raw === '') { out[key] = null; continue; }
    const value = Number(raw);
    if (!Number.isFinite(value) || value < min || value > max) return { ok: false, error: `${key} की वैध संख्या दर्ज करें।` };
    out[key] = value;
  }
  for (const key of ['distanceDeliveryEnabled', 'rainNightSurgeEnabled']) {
    if (!Object.prototype.hasOwnProperty.call(body, key)) continue;
    if (typeof body[key] !== 'boolean') return { ok: false, error: `${key} true/false होना चाहिए।` };
    out[key] = body[key];
  }
  if (Object.prototype.hasOwnProperty.call(body, 'distanceSlabs')) {
    if (!Array.isArray(body.distanceSlabs) || body.distanceSlabs.length > 50) return { ok: false, error: 'Distance slabs की सूची मान्य नहीं है।' };
    const keys = ['minKm', 'maxKm', 'customerDeliveryFee', 'platformFee', 'minOrderAmount', 'riderPayout'];
    const slabs = [];
    for (const [index, raw] of body.distanceSlabs.entries()) {
      if (!raw || typeof raw !== 'object') return { ok: false, error: `स्लैब ${index + 1} मान्य नहीं है।` };
      const row = {};
      for (const key of keys) {
        const value = raw[key] === '' || raw[key] === null || raw[key] === undefined ? NaN : Number(raw[key]);
        if (!Number.isFinite(value) || value < 0) return { ok: false, error: `स्लैब ${index + 1}: ${key} शून्य या उससे अधिक भरें।` };
        row[key] = value;
      }
      if (row.maxKm <= row.minKm) return { ok: false, error: `स्लैब ${index + 1} में Max KM, Min KM से बड़ा होना चाहिए।` };
      slabs.push(row);
    }
    slabs.sort((a, b) => a.minKm - b.minKm || a.maxKm - b.maxKm);
    for (let i = 1; i < slabs.length; i += 1) {
      if (slabs[i].minKm < slabs[i - 1].maxKm) return { ok: false, error: `दूरी स्लैब ${i} और ${i + 1} overlap करते हैं।` };
    }
    out.distanceSlabs = slabs;
  }
  return { ok: true, config: out };
}

app.get('/api/super/distance-delivery', requireSuperAdmin, async (req, res) => {
  try {
    const doc = await StoreSettings.findOne({ key: 'default' })
      .select('distanceDeliveryEnabled roadFactor basePetrolPrice currentPetrolPrice bikeMileageKmPerL rainNightSurgeEnabled rainNightSurgeAmount distanceSlabs').lean();
    res.json({
      distanceDeliveryEnabled: doc?.distanceDeliveryEnabled === true,
      roadFactor: doc?.roadFactor ?? null, basePetrolPrice: doc?.basePetrolPrice ?? null,
      currentPetrolPrice: doc?.currentPetrolPrice ?? null, bikeMileageKmPerL: doc?.bikeMileageKmPerL ?? null,
      rainNightSurgeEnabled: doc?.rainNightSurgeEnabled === true, rainNightSurgeAmount: doc?.rainNightSurgeAmount ?? null,
      distanceSlabs: Array.isArray(doc?.distanceSlabs) ? doc.distanceSlabs : [],
    });
  } catch (err) { res.status(500).json({ error: 'Distance delivery config लोड नहीं हुआ।' }); }
});

app.put('/api/super/distance-delivery', requireSuperAdmin, async (req, res) => {
  try {
    const checked = validateDistanceConfig(req.body || {});
    if (!checked.ok) return res.status(400).json({ error: checked.error });
    await StoreSettings.findOneAndUpdate({ key: 'default' }, { $set: checked.config }, { upsert: true, runValidators: true });
    _cachedBrandConfig = null;
    invalidatePublicReadCache();
    const brand = await getBrandConfig();
    res.json({ ok: true, config: {
      distanceDeliveryEnabled: brand.distanceDeliveryEnabled, roadFactor: brand.roadFactor,
      basePetrolPrice: brand.basePetrolPrice, currentPetrolPrice: brand.currentPetrolPrice,
      bikeMileageKmPerL: brand.bikeMileageKmPerL, rainNightSurgeEnabled: brand.rainNightSurgeEnabled,
      rainNightSurgeAmount: brand.rainNightSurgeAmount, distanceSlabs: brand.distanceSlabs,
    } });
  } catch (err) {
    console.error('PUT /api/super/distance-delivery error:', err);
    res.status(500).json({ error: 'Distance delivery config सेव नहीं हुआ।' });
  }
});

app.post('/api/super/billing/preview', requireSuperAdmin, async (req, res) => {
  const checked = validateBillingBands(req.body?.billingBands);
  if (!checked.ok) return res.status(400).json({ error: checked.error });
  const subtotal = Number(req.body?.subtotal);
  const discountAmount = Number(req.body?.discountAmount || 0);
  if (!Number.isFinite(subtotal) || subtotal < 0 || !Number.isFinite(discountAmount) || discountAmount < 0 || discountAmount > subtotal) {
    return res.status(400).json({ error: 'Enter a valid subtotal and discount.' });
  }
  const savedBrand = await getBrandConfig();
  const gstEnabled = Object.prototype.hasOwnProperty.call(req.body || {}, 'gstEnabled')
    ? req.body.gstEnabled === true
    : savedBrand.gstEnabled === true;
  const result = computeOrderBillCharges(subtotal, { billingBands: checked.bands, gstEnabled }, { discountAmount });
  if (result.error) return res.status(400).json({ error: result.error, code: result.errorCode });
  res.json({ preview: result });
});

app.put('/api/super/branding', requireSuperAdmin, async (req, res) => {
  try {
    const { brandNameHi, brandNameEn, brandTaglineHi, brandTaglineEn } = req.body || {};
    const cleanHi = String(brandNameHi || '').trim().slice(0, 50);
    const cleanEn = String(brandNameEn || '').trim().slice(0, 50);
    if (!cleanHi || !cleanEn) {
      return res.status(400).json({ error: 'हिंदी और अंग्रेज़ी दोनों ब्रांड नाम आवश्यक हैं (Brand name required).' });
    }
    const cleanTagHi =
      brandTaglineHi !== undefined
        ? String(brandTaglineHi).trim().slice(0, 120)
        : 'हर दुकान • हर सामान • सीधी डिलीवरी';
    const cleanTagEn =
      brandTaglineEn !== undefined
        ? String(brandTaglineEn).trim().slice(0, 120)
        : 'Every Local Shop • Direct Delivery';

    const setFields = {
      brandNameHi: cleanHi,
      brandNameEn: cleanEn,
      brandTaglineHi: cleanTagHi,
      brandTaglineEn: cleanTagEn,
    };

    await StoreSettings.findOneAndUpdate(
      { key: 'default' },
      { $set: setFields },
      { upsert: true }
    );

    _cachedBrandConfig = null;
    invalidatePublicReadCache();
    const brand = await getBrandConfig();
    res.json({ ok: true, brand });
  } catch (err) {
    console.error('PUT /api/super/branding error:', err);
    res.status(500).json({ error: 'Failed to update platform branding.' });
  }
});

app.get('/api/super/pool-riders', requireSuperAdmin, async (req, res) => {
  try {
    const riders = await Rider.find({ isPoolRider: true })
      .populate('villageId', 'nameHi nameEn slug')
      .sort({ createdAt: -1 })
      .lean();
    res.json({
      poolRiders: riders.map((r) => ({
        ...r,
        _id: String(r._id),
        villageId: r.villageId ? String(r.villageId._id || r.villageId) : '',
        villageNameHi: r.villageId?.nameHi || '',
        villageNameEn: r.villageId?.nameEn || '',
        isOnline: isRiderEffectivelyOnline(r),
      })),
    });
  } catch (err) {
    console.error('GET /api/super/pool-riders error:', err);
    res.status(500).json({ error: 'Failed to load pool riders.' });
  }
});

app.post('/api/super/pool-riders', requireSuperAdmin, async (req, res) => {
  try {
    const { villageId, name, phone, vehicleNote, username, password } = req.body || {};
    if (!villageId || !mongoose.Types.ObjectId.isValid(villageId)) {
      return res.status(400).json({ error: 'कृपया राइडर का क्षेत्र चुनें (Valid villageId required).' });
    }
    const vil = await Village.findById(villageId).lean();
    if (!vil) return res.status(404).json({ error: 'चुना गया क्षेत्र नहीं मिला।' });

    const cleanName = typeof name === 'string' ? name.trim() : '';
    const cleanPhone = normalizeIndianPhone(phone);
    if (cleanName.length < 2 || !cleanPhone) {
      return res.status(400).json({ error: 'राइडर का नाम और 10-अंकों का मोबाइल नंबर आवश्यक है।' });
    }
    const displayUser = cleanRiderUsernameDisplay(username);
    const cleanUser = normalizeRiderUsername(username);
    if (!cleanUser || !displayUser) {
      return res.status(400).json({ error: 'राइडर यूज़रनेम (4–20 अक्षर, a-z/A-Z/0-9) आवश्यक है।' });
    }
    if (!validateRiderPassword(password)) {
      return res.status(400).json({ error: 'राइडर पासवर्ड कम से कम 6 अक्षरों का होना चाहिए।' });
    }
    if (await Rider.exists({ username: cleanUser })) {
      return res.status(400).json({ error: 'यह राइडर यूज़रनेम पहले से लिया जा चुका है।' });
    }

    const created = await Rider.create({
      shopId: null,
      villageId: vil._id,
      isPoolRider: true,
      name: cleanName.slice(0, 80),
      phone: cleanPhone,
      vehicleNote: vehicleNote ? String(vehicleNote).trim().slice(0, 60) : 'Zone Bike Pool',
      username: cleanUser,
      usernameDisplay: displayUser,
      passwordHash: hashVendorPassword(password),
      isActive: true,
    });

    const out = created.toObject();
    delete out.passwordHash;
    res.status(201).json({
      rider: {
        ...out,
        _id: String(out._id),
        villageId: String(vil._id),
        villageNameHi: vil.nameHi,
        villageNameEn: vil.nameEn,
      },
    });
  } catch (err) {
    if (err.code === 11000) {
      return res.status(400).json({ error: 'इस नंबर या यूज़रनेम का पूल राइडर पहले से मौजूद है।' });
    }
    console.error('POST /api/super/pool-riders error:', err);
    res.status(500).json({ error: 'Failed to create pool rider.' });
  }
});

app.put('/api/super/pool-riders/:id', requireSuperAdmin, validateObjectId, async (req, res) => {
  try {
    const existing = await Rider.findOne({ _id: req.params.id, isPoolRider: true }).lean();
    if (!existing) return res.status(404).json({ error: 'पूल राइडर नहीं मिला।' });
    const updates = {};
    if (req.body.villageId && mongoose.Types.ObjectId.isValid(req.body.villageId)) {
      updates.villageId = req.body.villageId;
    }
    if (req.body.name && String(req.body.name).trim().length >= 2) {
      updates.name = String(req.body.name).trim().slice(0, 80);
    }
    if (req.body.phone) {
      const cp = normalizeIndianPhone(req.body.phone);
      if (!cp) return res.status(400).json({ error: 'मान्य 10-अंकीय मोबाइल नंबर दें।' });
      updates.phone = cp;
    }
    if (req.body.vehicleNote !== undefined) updates.vehicleNote = String(req.body.vehicleNote || '').trim().slice(0, 60);
    if (req.body.isActive !== undefined) {
      updates.isActive = Boolean(req.body.isActive);
      if (req.body.isActive === false) {
        updates.isOnline = false;
        updates.onlineChangedAt = new Date();
      }
    }
    if (req.body.username !== undefined) {
      const displayUser = cleanRiderUsernameDisplay(req.body.username);
      const cu = normalizeRiderUsername(req.body.username);
      if (!cu || !displayUser) return res.status(400).json({ error: 'मान्य यूज़रनेम दें (4–20 अक्षर, a-z/A-Z/0-9, dot या underscore)।' });
      if (cu !== existing.username && (await Rider.exists({ username: cu, _id: { $ne: existing._id } }))) {
        return res.status(400).json({ error: 'यह यूज़रनेम पहले से मौजूद है।' });
      }
      if (cu !== existing.username) updates.username = cu;
      if (displayUser !== (existing.usernameDisplay || '')) updates.usernameDisplay = displayUser;
    }
    if (req.body.password && String(req.body.password).trim() !== '') {
      if (!validateRiderPassword(req.body.password)) {
        return res.status(400).json({ error: 'पासवर्ड कम से कम 6 अक्षरों का होना चाहिए।' });
      }
      updates.passwordHash = hashVendorPassword(req.body.password);
    }

    const updated = await Rider.findByIdAndUpdate(req.params.id, { $set: updates }, { returnDocument: 'after' })
      .populate('villageId', 'nameHi nameEn slug')
      .lean();
    res.json({ rider: updated });
  } catch (err) {
    console.error('PUT /api/super/pool-riders/:id error:', err);
    res.status(500).json({ error: 'Failed to update pool rider.' });
  }
});

app.delete('/api/super/pool-riders/:id', requireSuperAdmin, validateObjectId, async (req, res) => {
  try {
    const deleted = await Rider.findOneAndDelete({ _id: req.params.id, isPoolRider: true }).lean();
    if (!deleted) return res.status(404).json({ error: 'पूल राइडर नहीं मिला।' });
    res.json({ deletedId: req.params.id });
  } catch (err) {
    console.error('DELETE /api/super/pool-riders/:id error:', err);
    res.status(500).json({ error: 'Failed to delete pool rider.' });
  }
});

app.get('/api/push/public-key', async (req, res) => {
  try {
    const vapid = await getOrInitVapidKeys();
    res.json({ publicKey: vapid.publicKey });
  } catch (err) {
    console.error('GET /api/push/public-key error:', err);
    res.status(500).json({ error: 'Could not load push configuration.' });
  }
});

app.post('/api/push/subscribe', pushSubLimiter, async (req, res) => {
  try {
    const { subscription, role, shopId, villageId, phone } = req.body || {};
    if (
      !subscription ||
      typeof subscription.endpoint !== 'string' ||
      !isSafePushEndpoint(subscription.endpoint) ||
      !subscription.keys ||
      typeof subscription.keys.p256dh !== 'string' ||
      typeof subscription.keys.auth !== 'string'
    ) {
      return res.status(400).json({ error: 'Invalid push subscription endpoint or keys.' });
    }
    const p256Buf = Buffer.from(subscription.keys.p256dh, 'base64url');
    const authBuf = Buffer.from(subscription.keys.auth, 'base64url');
    if (p256Buf.length !== 65 || p256Buf[0] !== 0x04 || authBuf.length !== 16) {
      return res.status(400).json({ error: 'Malformed push encryption keys.' });
    }

    let verifiedRole = 'CUSTOMER';
    let verifiedShopId = shopId && mongoose.Types.ObjectId.isValid(shopId) ? shopId : null;
    let verifiedVillageId = villageId && mongoose.Types.ObjectId.isValid(villageId) ? villageId : null;
    let verifiedRiderId = null;
    let verifiedVendorSessionId = '';

    const authHeader = req.headers.authorization || '';
    const bearer = authHeader.startsWith('Bearer ') ? authHeader.slice(7).trim() : '';

    if (role === 'SUPER_ADMIN' || role === 'VENDOR') {
      const adminPayload = verifyAdminToken(bearer);
      const sbPayload = !adminPayload ? verifySoundboxPulseToken(bearer) : null;
      const validAdmin = adminPayload || (sbPayload && (sbPayload.role === 'SUPER_ADMIN' || sbPayload.role === 'VENDOR') ? sbPayload : null);
      if (validAdmin) {
        verifiedRole = validAdmin.role === 'SUPER_ADMIN' ? 'SUPER_ADMIN' : 'VENDOR';
        if (validAdmin.role === 'VENDOR' && validAdmin.shopId) {
          verifiedShopId = validAdmin.shopId;
          verifiedVendorSessionId = validAdmin.vendorSessionId || '';
        }
      }
    } else if (role === 'RIDER') {
      const riderPayload = verifyRiderToken(bearer);
      const sbRiderPayload = !riderPayload ? verifySoundboxPulseToken(bearer) : null;
      const validRider = riderPayload || (sbRiderPayload && sbRiderPayload.role === 'RIDER' ? sbRiderPayload : null);
      if (validRider) {
        verifiedRole = 'RIDER';
        verifiedRiderId = validRider.riderId;
        verifiedShopId = validRider.shopId;
      }
    } else if (!role && bearer) {
      // Auto-heal / SW pushsubscriptionchange fallback using lifetime Soundbox pulse token
      const sbPayload = verifySoundboxPulseToken(bearer);
      if (sbPayload) {
        if (sbPayload.role === 'SUPER_ADMIN' || sbPayload.role === 'VENDOR') {
          verifiedRole = sbPayload.role;
          if (sbPayload.shopId && mongoose.Types.ObjectId.isValid(sbPayload.shopId)) {
            verifiedShopId = sbPayload.shopId;
          }
          if (sbPayload.role === 'VENDOR') verifiedVendorSessionId = sbPayload.vendorSessionId || '';
        } else if (sbPayload.role === 'RIDER') {
          verifiedRole = 'RIDER';
          verifiedRiderId = sbPayload.riderId;
          verifiedShopId = sbPayload.shopId;
        }
      }
    }

    const cleanPhone = normalizeIndianPhone(phone || '');
    let verifiedCustomerPhone = false;
    if (verifiedRole === 'CUSTOMER' && cleanPhone) {
      const [customerSession, pinSessionPhone] = await Promise.all([
        getVerifiedCustomerSession(req),
        getVerifiedPinSessionPhone(req),
      ]);
      verifiedCustomerPhone = Boolean(customerSession?.allowedPhones?.includes(cleanPhone) || pinSessionPhone === cleanPhone);
    }

    // CRITICAL LIFETIME SOUNDBOX SAFEGUARD:
    // If a Shopkeeper (VENDOR), Super Admin, or Rider has active 24x7 Background Alerts on this browser/APK,
    // a passive CUSTOMER subscription (e.g. browsing storefront after logging out) must NEVER overwrite their
    // VENDOR / RIDER / SUPER_ADMIN role! Instead, preserve their staff role & shopId/riderId while also
    // recording `phone` + `villageId` so BOTH staff alerts AND customer alerts work on the same device!
    if (verifiedRole === 'CUSTOMER') {
      const existingSub = await PushSubscription.findOne({ endpoint: subscription.endpoint })
        .select('role shopId riderId phone villageId vendorSessionId')
        .lean()
        .catch(() => null);
      if (existingSub && ['VENDOR', 'RIDER', 'SUPER_ADMIN'].includes(existingSub.role)) {
        verifiedRole = existingSub.role;
        verifiedShopId = existingSub.shopId || verifiedShopId;
        verifiedRiderId = existingSub.riderId || verifiedRiderId;
        verifiedVendorSessionId = existingSub.vendorSessionId || verifiedVendorSessionId;
      }
    }

    const updateSet = {
      endpoint: subscription.endpoint,
      keys: {
        p256dh: subscription.keys.p256dh,
        auth: subscription.keys.auth,
      },
      role: verifiedRole,
      shopId: verifiedShopId,
      riderId: verifiedRiderId,
      vendorSessionId: verifiedRole === 'VENDOR' ? verifiedVendorSessionId : '',
      userAgent: String(req.headers['user-agent'] || '').slice(0, 250),
      lastActiveAt: new Date(),
    };
    if (verifiedVillageId) updateSet.villageId = verifiedVillageId;
    if (cleanPhone && (verifiedRole !== 'CUSTOMER' || verifiedCustomerPhone)) updateSet.phone = cleanPhone;

    await PushSubscription.findOneAndUpdate(
      { endpoint: subscription.endpoint },
      { $set: updateSet },
      { upsert: true, returnDocument: 'after' }
    );

    res.json({ ok: true, role: verifiedRole });
  } catch (err) {
    console.error('POST /api/push/subscribe error:', err);
    res.status(500).json({ error: 'Failed to save notification subscription.' });
  }
});

app.post('/api/push/unsubscribe', pushSubLimiter, async (req, res) => {
  try {
    const endpoint = req.body && typeof req.body.endpoint === 'string' ? req.body.endpoint.trim() : '';
    const targetRole = req.body && typeof req.body.role === 'string' ? req.body.role.trim() : '';
    if (endpoint) {
      if (targetRole === 'CUSTOMER') {
        // If this device also holds an active VENDOR / RIDER / SUPER_ADMIN soundbox role, keep the staff alert alive!
        const existing = await PushSubscription.findOne({ endpoint }).select('role').lean().catch(() => null);
        if (existing && ['VENDOR', 'RIDER', 'SUPER_ADMIN'].includes(existing.role)) {
          await PushSubscription.updateOne({ endpoint }, { $set: { phone: '' } }).catch(() => {});
          return res.json({ ok: true, preservedRole: existing.role });
        }
      }
      await PushSubscription.deleteOne({ endpoint }).catch(() => {});
    }
    res.json({ ok: true });
  } catch {
    res.status(500).json({ error: 'Failed to unsubscribe.' });
  }
});

app.get('/api/admin/push/stats', requireAdmin, async (req, res) => {
  try {
    const isSuper = req.admin && req.admin.role === 'SUPER_ADMIN';
    const custFilter = isSuper
      ? { role: 'CUSTOMER' }
      : { role: 'CUSTOMER', shopId: req.scopedShopId };
    // Vendor management view must contain only that vendor's own notices; global
    // and Super Admin notices remain visible to customers, not to other vendors.
    const noticeFilter = isSuper
      ? { isActive: true }
      : { isActive: true, shopId: req.scopedShopId, senderRole: 'VENDOR' };
    const [customerCount, vendorCount, riderCount, notices] = await Promise.all([
      PushSubscription.countDocuments(custFilter),
      PushSubscription.countDocuments(
        isSuper ? { role: { $in: ['VENDOR', 'SUPER_ADMIN'] } } : { role: 'VENDOR', shopId: req.scopedShopId }
      ),
      PushSubscription.countDocuments(isSuper ? { role: 'RIDER' } : { role: 'RIDER', shopId: req.scopedShopId }),
      CustomerNotice.find(noticeFilter).sort({ createdAt: -1 }).limit(15).lean(),
    ]);
    res.json({
      customerCount,
      vendorCount,
      riderCount,
      customers: customerCount,
      vendors: vendorCount,
      riders: riderCount,
      notices,
    });
  } catch (err) {
    res.status(500).json({ error: 'Failed to load notification stats.' });
  }
});

app.delete('/api/admin/notices/:id', requireAdmin, validateObjectId, async (req, res) => {
  try {
    const isSuper = req.admin && req.admin.role === 'SUPER_ADMIN';
    const q = isSuper
      ? { _id: req.params.id }
      : { _id: req.params.id, shopId: req.scopedShopId, senderRole: 'VENDOR' };
    const doc = await CustomerNotice.findOneAndDelete(q).lean();
    if (!doc) return res.status(404).json({ error: 'सूचना नहीं मिली।' });
    invalidatePublicReadCache(doc.shopId || null);
    res.json({ ok: true, deletedId: req.params.id });
  } catch {
    res.status(500).json({ error: 'सूचना हटाने में त्रुटि आई।' });
  }
});

app.post('/api/admin/push/broadcast', requireAdmin, pushBroadcastLimiter, async (req, res) => {
  try {
    const { title, body, couponCode, targetScope } = req.body || {};
    const cleanTitle = String(title || '').trim().slice(0, 90);
    const cleanBody = String(body || '').trim().slice(0, 220);
    const cleanCoupon = String(couponCode || '').trim().toUpperCase().slice(0, 24);
    if (cleanTitle.length < 3 || cleanBody.length < 4) {
      return res.status(400).json({ error: 'कृपया नोटिफिकेशन का शीर्षक (Title) और संदेश (Message) दोनों लिखें।' });
    }
    const isSuper = req.admin && req.admin.role === 'SUPER_ADMIN';
    const isGlobal = isSuper && (targetScope === 'ALL' || targetScope === 'ALL_VILLAGES');
    if (!isSuper && cleanCoupon) {
      const ownedCoupon = await Coupon.findOne({ shopId: req.scopedShopId, code: cleanCoupon, isActive: true })
        .select('expiresAt usageLimit usedCount')
        .lean();
      const couponUnavailable = !ownedCoupon ||
        (ownedCoupon.expiresAt && new Date(ownedCoupon.expiresAt) <= new Date()) ||
        (ownedCoupon.usageLimit > 0 && (ownedCoupon.usedCount || 0) >= ownedCoupon.usageLimit);
      if (couponUnavailable) {
        return res.status(400).json({ code: 'COUPON_NOT_OWNED', error: 'यह कूपन आपकी दुकान का सक्रिय और उपलब्ध कूपन नहीं है।' });
      }
    }
    const shopSlug = (req.scopedShop && req.scopedShop.slug) || '';
    const urlParams = new URLSearchParams();
    if (shopSlug && !isGlobal) urlParams.set('shop', shopSlug);
    if (cleanCoupon) urlParams.set('coupon', cleanCoupon);
    const targetUrl = urlParams.toString() ? `/?${urlParams.toString()}` : '/';

    // 1. Save to CustomerNotice so every customer sees it immediately inside the Home Page 🔔 Notification Bell!
    const brand = await getBrandConfig();
    const createdNotice = await CustomerNotice.create({
      shopId: isGlobal ? null : (req.scopedShopId || null),
      senderRole: isSuper ? 'SUPER_ADMIN' : 'VENDOR',
      shopNameHi: isGlobal ? `${brand.brandNameHi} (सभी दुकानें)` : ((req.scopedShop && req.scopedShop.nameHi) || 'दुकान'),
      shopNameEn: isGlobal ? `${brand.brandNameEn} (All Shops)` : ((req.scopedShop && req.scopedShop.nameEn) || 'Shop'),
      title: cleanTitle,
      body: cleanBody,
      couponCode: cleanCoupon,
      isActive: true,
      expiresAt: new Date(Date.now() + 7 * 24 * 60 * 60 * 1000),
    });
    invalidatePublicReadCache(isGlobal ? null : (req.scopedShopId || null));

    // 2. Also send Lock-Screen Web Push ONLY to role='CUSTOMER' (strictly zero Vendor/Rider connection)
    const filter = isGlobal
      ? { role: 'CUSTOMER' }
      : { role: 'CUSTOMER', shopId: req.scopedShopId };

    const result = await dispatchWebPushFilter(
      filter,
      {
        type: 'PROMO_OFFER',
        title: cleanTitle,
        body: cleanBody,
        couponCode: cleanCoupon,
        url: targetUrl,
        tag: `promo-${Date.now()}`,
        vibrate: [300, 120, 300],
      },
      { urgency: 'high', ttl: 43200 }
    );
    res.json({
      ok: true,
      notice: createdNotice,
      sent: result.sent,
      totalSubscribers: result.total,
    });
  } catch (err) {
    console.error('POST /api/admin/push/broadcast error:', err);
    res.status(500).json({ error: 'Failed to broadcast notification.' });
  }
});

// --- 4-LOCK ANTI-CHEAT UNREACHABLE CUSTOMER / REFUND PROTECTION ---
const UNREACHABLE_GEOFENCE_MAX_M = 95; // Rider MUST physically stand within 95m of customer's GPS pin!
const UNREACHABLE_WAIT_MS = 3 * 60 * 1000; // Mandatory 3-minute wait while customer gets lock-screen alert!

app.post('/api/rider/orders/:id/report-unreachable', riderApiLimiter, requireRider, validateObjectId, async (req, res) => {
  try {
    const { lat, lng, accuracy, reason } = req.body || {};
    const order = await Order.findOne(buildRiderAssignedOrderBaseFilter(req, req.params.id)).lean();
    if (!order) return res.status(404).json({ error: 'ऑर्डर नहीं मिला।' });
    if (order.status !== 'Out for Delivery') {
      return res.status(400).json({ error: 'केवल "रास्ते में (Out for Delivery)" स्थिति वाले ऑर्डर पर ही यह रिपोर्ट की जा सकती है।' });
    }
    if (order.unreachableDispute && order.unreachableDispute.status === 'CUSTOMER_DENIED') {
      return res.status(403).json({
        code: 'CUSTOMER_CONFIRMED_ACTIVE',
        error: 'ग्राहक ने अभी पुष्टि की है कि वह घर पर है या सामान ले चुका है! कृपया ग्राहक से डिलीवरी कोड लें।',
      });
    }
    if (typeof lat !== 'number' || typeof lng !== 'number' || !Number.isFinite(lat) || !Number.isFinite(lng)) {
      return res.status(400).json({ code: 'RIDER_GPS_REQUIRED', error: 'सबूत के लिए राइडर की लाइव GPS लोकेशन चालू होना ज़रूरी है।' });
    }
    if (typeof accuracy === 'number' && accuracy > 80) {
      return res.status(400).json({
        code: 'RIDER_GPS_WEAK',
        error: `आपकी GPS सटीकता कम है (±${Math.round(accuracy)}m)। कृपया खुले आसमान में ग्राहक के दरवाज़े पर खड़े होकर दबाएँ।`,
      });
    }

    let distM = 0;
    if (order.gpsLocation && Number.isFinite(order.gpsLocation.lat) && Number.isFinite(order.gpsLocation.lng)) {
      distM = Math.round(haversineDistanceMeters(lat, lng, order.gpsLocation.lat, order.gpsLocation.lng));
      if (distM > UNREACHABLE_GEOFENCE_MAX_M) {
        return res.status(403).json({
          code: 'TOO_FAR_FROM_CUSTOMER',
          distanceM: distM,
          error: `🔒 सुरक्षा लॉक: आप ग्राहक की लोकेशन से ${distM} मीटर दूर हैं! यह बटन तभी काम करेगा जब आप ग्राहक के घर के पास (95 मीटर के अंदर) पहुँचकर दबाएँगे।`,
        });
      }
    }

    const now = new Date();
    await Order.updateOne(
      { _id: order._id },
      {
        $set: {
          unreachableDispute: {
            status: 'ALERTED',
            reportedByRole: 'RIDER',
            reportedAt: now,
            riderGpsLat: Number(lat.toFixed(6)),
            riderGpsLng: Number(lng.toFixed(6)),
            distanceFromCustomerM: distM,
            reason: String(reason || 'ग्राहक फ़ोन नहीं उठा रहा / दरवाज़े पर नहीं मिला').trim().slice(0, 180),
            customerRespondedAt: null,
            customerResponse: '',
            resolvedAt: null,
          },
        },
      }
    );

    // Immediately alert Customer on Lock-Screen so Rider/Shopkeeper CANNOT lie if food was actually delivered!
    dispatchWebPushFilter(
      { role: 'CUSTOMER', phone: order.phone },
      {
        type: 'DELIVERY_ALERT',
        title: `🚨 डिलीवरी बॉय आपके दरवाज़े पर है! (${order.orderNumber})`,
        body: `आपसे संपर्क नहीं हो पा रहा! यदि आपने सामान ले लिया है या लेना चाहते हैं तो तुरंत खोलकर "हाँ" दबाएँ, वरना ऑर्डर रद्द व नंबर ब्लॉक हो जाएगा।`,
        url: '/?trackOrder=1',
        tag: `urgent-del-${order.orderNumber}`,
        requireInteraction: true,
        vibrate: [600, 150, 600, 150, 800],
      },
      { urgency: 'high', ttl: 1800 }
    ).catch(() => {});

    res.json({
      ok: true,
      waitSeconds: Math.ceil(UNREACHABLE_WAIT_MS / 1000),
      distanceM: distM,
      reportedAt: now.toISOString(),
    });
  } catch (err) {
    console.error('POST /api/rider/orders/:id/report-unreachable error:', err);
    res.status(500).json({ error: 'रिपोर्ट सेव नहीं हो सकी।' });
  }
});

async function finalizeUnreachableOrderClaim(order, actorLabel = 'RIDER') {
  const now = new Date();
  if (!order.unreachableDispute || order.unreachableDispute.status !== 'ALERTED') {
    return { status: 400, body: { error: 'पहले ग्राहक के घर पर जाकर अलर्ट भेजना ज़रूरी है।' } };
  }
  const elapsedMs = now.getTime() - new Date(order.unreachableDispute.reportedAt).getTime();
  if (elapsedMs < UNREACHABLE_WAIT_MS) {
    const remSec = Math.ceil((UNREACHABLE_WAIT_MS - elapsedMs) / 1000);
    return {
      status: 429,
      body: {
        code: 'WAIT_TIMER_ACTIVE',
        retryAfterSec: remSec,
        error: `कृपया ग्राहक के जवाब के लिए अभी ${remSec} सेकंड और प्रतीक्षा करें।`,
      },
    };
  }

  // LOCK #4: Monthly Fair Refund Quota (max 5% of monthly orders or min 2 orders; above that -> Super Admin review)
  const thirtyDaysAgo = new Date(now.getTime() - 30 * 24 * 60 * 60 * 1000);
  const [monthlyDelivered, monthlyRefundedDisputes] = await Promise.all([
    Order.countDocuments({ shopId: order.shopId, status: 'Delivered', createdAt: { $gte: thirtyDaysAgo } }),
    Order.countDocuments({
      shopId: order.shopId,
      'unreachableDispute.status': 'REFUNDED',
      createdAt: { $gte: thirtyDaysAgo },
    }),
  ]);
  const allowedAutoRefunds = Math.max(2, Math.ceil(monthlyDelivered * 0.05));
  const withinQuota = monthlyRefundedDisputes < allowedAutoRefunds;

  const updated = await Order.findOneAndUpdate(
    {
      _id: order._id,
      status: 'Out for Delivery',
      'unreachableDispute.status': 'ALERTED',
    },
    {
      $set: {
        status: 'Cancelled',
        cancelledBy: 'Admin',
        cancelledAt: now,
        stockRestored: true,
        paymentCollectedMode: 'Pending',
        'unreachableDispute.status': withinQuota ? 'REFUNDED' : 'PENDING_SUPER',
        'unreachableDispute.resolvedAt': now,
        adminNote: `${order.adminNote ? order.adminNote + ' | ' : ''}ग्राहक दरवाज़े पर नहीं मिला (GPS जाँच: ${order.unreachableDispute.distanceFromCustomerM ?? 0}m, ${actorLabel})`.slice(0, 250),
      },
    },
    { returnDocument: 'after' }
  ).lean();

  if (!updated) {
    return { status: 409, body: { error: 'ऑर्डर की स्थिति पहले ही बदल चुकी है।' } };
  }

  if (!order.stockRestored) {
    await restoreMenuStockSafely(order.items).catch(() => {});
  }
  if (order.couponCode) {
    await Coupon.updateOne(
      { shopId: order.shopId, code: order.couponCode, usedCount: { $gt: 0 } },
      { $inc: { usedCount: -1 } }
    );
    invalidatePublicReadCache(order.shopId);
  }

  // LOCK #3: Auto-block this fake/refusing phone number for 30 days on this shop!
  // (Prevents Vendor/Rider from falsely marking real paying loyal customers as "unreachable" to steal ₹5!)
  const blockExpiry = new Date(now.getTime() + 30 * 24 * 60 * 60 * 1000);
  await BlockedNumber.findOneAndUpdate(
    { shopId: order.shopId, phone: order.phone },
    {
      $set: {
        shopId: order.shopId,
        phone: order.phone,
        reason: `Auto-Blocked (30d): डिलीवरी पर ग्राहक नहीं मिला / मना किया (${order.orderNumber})`,
        blockedAt: now,
        expiresAt: blockExpiry,
      },
    },
    { upsert: true }
  ).catch(() => {});

  let feeRefunded = false;
  if (withinQuota && updated.platformFeeDeducted) {
    const refRes = await settleOrderPlatformFee(updated._id, 'Cancelled', {
      allowRefund: true,
      refundReason: `ग्राहक नहीं मिला (GPS सत्यापित ${order.unreachableDispute.distanceFromCustomerM ?? 0}m)`,
    }).catch(() => null);
    feeRefunded = !!(refRes && refRes.action === 'REFUNDED');
  }

  // Notify customer that order was cancelled & number restricted for 30 days (exposes any dishonest rider immediately!)
  dispatchWebPushFilter(
    { role: 'CUSTOMER', phone: order.phone },
    {
      type: 'ORDER_CANCELLED_UNREACHABLE',
      title: `⚠️ ऑर्डर ${order.orderNumber} रद्द (संपर्क नहीं हुआ)`,
      body: `राइडर के अनुसार आपने डिलीवरी नहीं ली, इसलिए नंबर 30 दिन के लिए रोका गया है। यदि आपने पैसे देकर सामान लिया है तो तुरंत ऐप में रिपोर्ट करें!`,
      url: '/?trackOrder=1',
      tag: `unreach-done-${order.orderNumber}`,
      requireInteraction: true,
    },
    { urgency: 'high', ttl: 43200 }
  ).catch(() => {});

  return {
    status: 200,
    body: {
      ok: true,
      feeRefunded,
      pendingSuperReview: !withinQuota,
      message: withinQuota
        ? '✅ ऑर्डर रद्द किया गया, फ़र्ज़ी नंबर 30 दिन के लिए ब्लॉक हुआ और दुकानदार की प्लेटफ़ॉर्म फ़ीस वॉलेट में वापस कर दी गई!'
        : '⚠️ ऑर्डर रद्द और नंबर ब्लॉक कर दिया गया है। मासिक ऑटो-रिफंड सीमा पूरी होने के कारण फ़ीस रिफंड सुपर एडमिन की जाँच के बाद होगा।',
    },
  };
}

app.post('/api/rider/orders/:id/finalize-unreachable', riderApiLimiter, requireRider, validateObjectId, async (req, res) => {
  try {
    const order = await Order.findOne(buildRiderAssignedOrderBaseFilter(req, req.params.id)).lean();
    if (!order) return res.status(404).json({ error: 'ऑर्डर नहीं मिला।' });
    const out = await finalizeUnreachableOrderClaim(order, `Rider:${req.rider.name}`);
    return res.status(out.status).json(out.body);
  } catch (err) {
    console.error('POST /api/rider/orders/:id/finalize-unreachable error:', err);
    res.status(500).json({ error: 'प्रक्रिया पूरी नहीं हो सकी।' });
  }
});

// Customer Truth-Check Endpoint: Customer can tap "I am here / I already received & paid!" to block fake rider claims!
app.post('/api/orders/:orderNumber/confirm-presence', orderHistoryActionLimiter, async (req, res) => {
  try {
    const cleanPhone = normalizeIndianPhone((req.body && req.body.phone) || '');
    const responseType = req.body && req.body.responseType === 'ALREADY_RECEIVED' ? 'ALREADY_RECEIVED' : 'WANT_ORDER';
    if (!cleanPhone) return res.status(400).json({ error: 'सही मोबाइल नंबर आवश्यक है।' });
    const cleanOrderNum = String(req.params.orderNumber || '').trim().toUpperCase();
    const order = await Order.findOne({ orderNumber: cleanOrderNum, phone: cleanPhone }).lean();
    if (!order) return res.status(404).json({ error: 'ऑर्डर नहीं मिला।' });
    if (!['ALERTED', 'REFUNDED', 'PENDING_SUPER'].includes(order.unreachableDispute?.status)) {
      return res.status(409).json({ code: 'PRESENCE_CONFIRMATION_UNAVAILABLE', error: 'इस ऑर्डर के लिए अभी उपस्थिति की पुष्टि उपलब्ध नहीं है।' });
    }

    const tokenSet = extractOrderTokenSet(req);
    const pinSessionPhone = await getVerifiedPinSessionPhone(req);
    const customerSession = await getVerifiedCustomerSession(req);
    const authAccount = await CustomerAccount.findOne({ $or: [{ phone: cleanPhone }, { secondaryPhone: cleanPhone }] }).select('phone secondaryPhone pinHash').lean();
    if (pinSessionPhone !== cleanPhone && !customerSession?.allowedPhones?.includes(cleanPhone) && ((authAccount && authAccount.pinHash) || !hasValidOrderToken(order, tokenSet))) {
      return res.status(403).json({ code: 'ORDER_TOKEN_REQUIRED', error: 'कृपया अपना पासकोड सत्यापित करें।' });
    }

    const now = new Date();
    if (responseType === 'ALREADY_RECEIVED') {
      // Customer declares they ALREADY paid & received food! Unblock customer if auto-blocked & flag fraud for Super Admin!
      await BlockedNumber.deleteOne({
        shopId: order.shopId,
        phone: cleanPhone,
        reason: { $regex: /^Auto-Blocked/ },
      }).catch(() => {});

      await Order.updateOne(
        { _id: order._id },
        {
          $set: {
            'unreachableDispute.status': 'CUSTOMER_DENIED',
            'unreachableDispute.customerRespondedAt': now,
            'unreachableDispute.customerResponse': 'ALREADY_RECEIVED',
            customerIssueReport: {
              reported: true,
              reason: '🚨 ग्राहक की पुष्टि: मैंने पैसे देकर ऑर्डर ले लिया है (राइडर ने गलत Unreachable रिपोर्ट किया)!',
              reportedAt: now,
            },
          },
        }
      );
      // Reverse any fraudulent refund immediately!
      if (['REFUNDED', 'PENDING_SUPER'].includes(order.unreachableDispute?.status) && order.status === 'Cancelled' && !order.platformFeeDeducted && order.platformFee > 0) {
        await Order.updateOne({ _id: order._id }, { $set: { status: 'Delivered', deliveredVia: 'Rider' } });
        await settleOrderPlatformFee(order._id, 'Delivered').catch(() => {});
      }
      return res.json({
        ok: true,
        message: '✅ धन्यवाद! आपकी पुष्टि दर्ज हो गई है और आपका नंबर पूरी तरह सुरक्षित/चालू है।',
      });
    }

    await Order.updateOne(
      { _id: order._id },
      {
        $set: {
          'unreachableDispute.status': 'CUSTOMER_DENIED',
          'unreachableDispute.customerRespondedAt': now,
          'unreachableDispute.customerResponse': 'WANT_ORDER',
        },
      }
    );
    res.json({
      ok: true,
      message: '✅ राइडर को तुरंत सूचित कर दिया गया है कि आप घर पर मौजूद हैं! कृपया डिलीवरी बॉय को अपना 4-अंकों का कोड बताएँ।',
    });
  } catch (err) {
    console.error('POST /api/orders/:orderNumber/confirm-presence error:', err);
    res.status(500).json({ error: 'पुष्टि सेव नहीं हो सकी।' });
  }
});

// ----------------------------------------------------------------------------
// 5B. ULTRA-LIGHTWEIGHT 24x7 SOUNDBOX TOKEN & HEARTBEAT ENDPOINTS
// Long-lived (180-day) read-only pulse tokens so Shopkeeper, Super Admin & Rider
// NEVER lose background lock-screen / Instagram / app-closed voice alerts even days
// after their 24h dashboard token expires!
// ----------------------------------------------------------------------------
const SOUNDBOX_SESSION_MS = 180 * 24 * 60 * 60 * 1000; // 180 days continuous 24x7 standby

function createSoundboxPulseToken({ role, shopId = null, riderId = null, vendorSessionId = '' } = {}) {
  const payload = {
    type: 'sb_pulse',
    role: String(role || 'VENDOR'),
    shopId: shopId ? String(shopId) : null,
    riderId: riderId ? String(riderId) : null,
    vendorSessionId: role === 'VENDOR' ? String(vendorSessionId || '') : '',
    iat: Date.now(),
    exp: Date.now() + SOUNDBOX_SESSION_MS,
  };
  const payloadB64 = Buffer.from(JSON.stringify(payload)).toString('base64url');
  const sig = crypto.createHmac('sha256', getTokenSecret()).update(`sb_pulse.${payloadB64}`).digest('base64url');
  return `sbpulse.${payloadB64}.${sig}`;
}

function verifySoundboxPulseToken(token) {
  if (!token || typeof token !== 'string' || !token.startsWith('sbpulse.')) return null;
  const parts = token.split('.');
  if (parts.length !== 3) return null;
  const [, payloadB64, sig] = parts;
  const expected = crypto.createHmac('sha256', getTokenSecret()).update(`sb_pulse.${payloadB64}`).digest('base64url');
  const a = Buffer.from(sig);
  const b = Buffer.from(expected);
  if (a.length !== b.length || !crypto.timingSafeEqual(a, b)) return null;
  try {
    const payload = JSON.parse(Buffer.from(payloadB64, 'base64url').toString('utf8'));
    if (payload.type !== 'sb_pulse' || !payload.exp || Date.now() > payload.exp) return null;
    return payload;
  } catch {
    return null;
  }
}

app.post('/api/admin/soundbox-token', requireAdmin, async (req, res) => {
  try {
    const role = req.admin && req.admin.role === 'SUPER_ADMIN' ? 'SUPER_ADMIN' : 'VENDOR';
    const shopId = role === 'VENDOR' ? req.scopedShopId : (req.headers['x-shop-id'] || null);
    const pulseToken = createSoundboxPulseToken({ role, shopId, vendorSessionId: req.admin?.vendorSessionId || '' });
    res.json({ ok: true, role, shopId: shopId ? String(shopId) : '', pulseToken });
  } catch {
    res.status(500).json({ error: 'Failed to issue soundbox token.' });
  }
});

app.post('/api/rider/soundbox-token', riderApiLimiter, requireRider, async (req, res) => {
  try {
    const pulseToken = createSoundboxPulseToken({
      role: 'RIDER',
      shopId: req.rider.shopId,
      riderId: req.rider._id,
    });
    res.json({ ok: true, role: 'RIDER', pulseToken });
  } catch {
    res.status(500).json({ error: 'Failed to issue rider soundbox token.' });
  }
});

app.get('/api/admin/soundbox-pulse', async (req, res) => {
  try {
    const authHeader = String(req.headers.authorization || '');
    const bearer = authHeader.startsWith('Bearer ') ? authHeader.slice(7).trim() : '';
    let role = null;
    let scopedShopId = null;

    const sbPayload = verifySoundboxPulseToken(bearer);
    if (sbPayload && (sbPayload.role === 'SUPER_ADMIN' || sbPayload.role === 'VENDOR')) {
      role = sbPayload.role;
      scopedShopId = sbPayload.shopId && mongoose.Types.ObjectId.isValid(sbPayload.shopId) ? sbPayload.shopId : null;
    } else {
      const adminPayload = verifyAdminToken(bearer);
      if (!adminPayload) return res.status(401).json({ error: 'Unauthorized soundbox session.' });
      role = adminPayload.role === 'SUPER_ADMIN' ? 'SUPER_ADMIN' : 'VENDOR';
      scopedShopId = role === 'VENDOR' ? adminPayload.shopId : null;
    }

    const headerShop = String(req.headers['x-shop-id'] || '').trim();
    if (role === 'SUPER_ADMIN' && headerShop && mongoose.Types.ObjectId.isValid(headerShop)) {
      scopedShopId = headerShop;
    }
    if (role === 'VENDOR') {
      const sessionId = sbPayload?.vendorSessionId || (verifyAdminToken(bearer) || {}).vendorSessionId || '';
      const active = scopedShopId ? await Shop.findById(scopedShopId).select('activeVendorSessionId').lean() : null;
      if (!sessionId || !active || sessionId !== active.activeVendorSessionId) {
        return res.status(401).json({ code: 'VENDOR_SESSION_REPLACED', error: 'Vendor session replaced by another device.' });
      }
    }

    // Respect Shop Open status: if a single shop is closed (isOpen === false), suppress order alerts until opened
    let shopIsOpen = true;
    if (scopedShopId) {
      const shopDoc = await Shop.findById(scopedShopId).select('isOpen isApproved nameHi').lean();
      if (!shopDoc || shopDoc.isApproved === false || shopDoc.isOpen === false) {
        shopIsOpen = false;
      }
    }
    if (!shopIsOpen) {
      return res.json({ ok: true, role, shopOpen: false, pendingCount: 0, orders: [] });
    }

    let filter = { status: 'Pending' };
    if (scopedShopId) {
      filter = { shopId: scopedShopId, status: 'Pending' };
    } else if (role === 'SUPER_ADMIN' && scopedShopId) {
      filter = { shopId: scopedShopId, status: 'Pending' };
    } else if (role === 'SUPER_ADMIN') {
      return res.json({ ok: true, role, shopOpen: true, pendingCount: 0, orders: [] });
    }

    const pendingOrders = await Order.find(filter)
      .sort({ createdAt: -1 })
      .limit(20)
      .select('orderNumber totalAmount shopId createdAt')
      .lean();
    res.json({
      ok: true,
      role,
      shopOpen: true,
      pendingCount: pendingOrders.length,
      orders: pendingOrders.map((o) => ({
        orderNumber: o.orderNumber,
        totalAmount: Number(o.totalAmount || 0),
        createdAt: o.createdAt,
      })),
    });
  } catch (err) {
    res.status(500).json({ error: 'Soundbox pulse failed.' });
  }
});

app.get('/api/rider/soundbox-pulse', riderApiLimiter, async (req, res) => {
  try {
    const authHeader = String(req.headers.authorization || '');
    const bearer = authHeader.startsWith('Bearer ') ? authHeader.slice(7).trim() : '';
    let riderId = null;
    let shopId = null;

    const sbPayload = verifySoundboxPulseToken(bearer);
    if (sbPayload && sbPayload.role === 'RIDER' && mongoose.Types.ObjectId.isValid(sbPayload.riderId)) {
      riderId = sbPayload.riderId;
      shopId = sbPayload.shopId;
    } else {
      const riderPayload = verifyRiderToken(bearer);
      if (!riderPayload) return res.status(401).json({ error: 'Unauthorized rider soundbox session.' });
      riderId = riderPayload.riderId;
      shopId = riderPayload.shopId;
    }

    const riderDoc = await Rider.findById(riderId).select('_id shopId villageId isPoolRider isActive isOnline').lean();
    if (!riderDoc || riderDoc.isActive === false) {
      return res.status(401).json({ error: 'Rider inactive.' });
    }
    const now = new Date();
    Rider.updateOne({ _id: riderDoc._id }, { $set: { lastSeenAt: now } }).catch(() => {});

    let pulseFilter;
    if (riderDoc.isPoolRider) {
      const assignedPoolOrders = {
        'assignedRider.riderId': riderDoc._id,
        status: { $in: ['Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery'] },
      };
      if (riderDoc.isOnline === true) {
        let zoneShopFilter = { isApproved: true };
        if (riderDoc.villageId) zoneShopFilter.villageId = riderDoc.villageId;
        const zoneShopIds = await Shop.find(zoneShopFilter).distinct('_id');
        pulseFilter = {
          $or: [
            assignedPoolOrders,
            {
              shopId: { $in: zoneShopIds },
              status: { $in: ['Accepted', 'Cooking', 'Packing', 'Ready for Pickup'] },
              riderPoolBroadcastAt: { $ne: null },
              $or: [{ 'assignedRider.riderId': null }, { assignedRider: null }],
            },
          ],
        };
      } else {
        pulseFilter = assignedPoolOrders;
      }
    } else {
      pulseFilter = {
        shopId: riderDoc.shopId || shopId,
        'assignedRider.riderId': riderDoc._id,
        status: { $in: ['Accepted', 'Cooking', 'Packing', 'Ready for Pickup', 'Out for Delivery'] },
      };
    }

    const activeOrders = await Order.find(pulseFilter)
      .sort({ createdAt: -1 })
      .limit(20)
      .select('orderNumber totalAmount status customerName address assignedRider createdAt')
      .lean();
    res.json({
      ok: true,
      role: 'RIDER',
      isPoolRider: Boolean(riderDoc.isPoolRider),
      isOnline: Boolean(riderDoc.isOnline),
      activeCount: activeOrders.length,
      orders: activeOrders.map((o) => ({
        orderNumber: o.orderNumber,
        totalAmount: Number(o.totalAmount || 0),
        status: o.status,
        claimable: !(o.assignedRider && o.assignedRider.riderId),
        customerName: o.assignedRider && o.assignedRider.riderId ? o.customerName || '' : '',
        createdAt: o.createdAt,
      })),
    });
  } catch (err) {
    res.status(500).json({ error: 'Rider soundbox pulse failed.' });
  }
});

// ----------------------------------------------------------------------------
// REAL HINDI MP3 VOICE PROXY FOR BACKGROUND WEBSITE / MOBILE CHROME SOUNDBOX
// Allows HTML5 <audio> + WebAudio Gain Boost to speak exact ₹ Hindi voice alerts
// even when website tab is minimized / phone screen is locked / browsing Instagram!
// ----------------------------------------------------------------------------
const hindiTtsCache = new Map();
const hindiTtsLimiter = createRateLimiter({
  max: 45,
  windowMs: 60 * 1000,
  errorMessage: 'Too many voice requests.',
});

function hindiTtsOriginGuard(req, res, next) {
  const originHeader = String(req.get('origin') || '').trim();
  const refererHeader = String(req.get('referer') || '').trim();
  let sourceOrigin = '';
  try {
    if (originHeader && originHeader !== 'null') sourceOrigin = new URL(originHeader).origin;
    else if (refererHeader) sourceOrigin = new URL(refererHeader).origin;
  } catch (_) {}
  if (!sourceOrigin || !allowedOrigins.includes(sourceOrigin)) {
    return res.status(403).end();
  }
  req.hindiTtsSourceOrigin = sourceOrigin;
  return next();
}

app.get('/api/tts/hindi', hindiTtsLimiter, hindiTtsOriginGuard, (req, res) => {
  try {
    if (typeof req.query.q !== 'string') return res.status(400).end();
    const rawText = req.query.q.trim();
    if (!rawText || rawText.length > 180 || /[\u0000-\u001f\u007f]/.test(rawText)) {
      return res.status(400).end();
    }
    const cached = hindiTtsCache.get(rawText);
    if (cached) {
      res.setHeader('Content-Type', 'audio/mpeg');
      res.setHeader('Cache-Control', 'public, max-age=86400');
      res.setHeader('Access-Control-Allow-Origin', req.hindiTtsSourceOrigin);
      res.setHeader('Vary', 'Origin');
      return res.send(cached);
    }
    const upstreamUrl = `https://translate.googleapis.com/translate_tts?ie=UTF-8&tl=hi&client=tw-ob&q=${encodeURIComponent(rawText)}`;
    const httpsReq = https.get(
      upstreamUrl,
      {
        headers: {
          'User-Agent': 'Mozilla/5.0 (Linux; Android 14) AppleWebKit/537.36 Chrome/124.0 Mobile Safari/537.36',
          Accept: 'audio/mpeg,audio/*;q=0.9,*/*;q=0.8',
        },
        timeout: 8000,
      },
      (upRes) => {
        if (upRes.statusCode !== 200) {
          upRes.resume();
          return res.status(502).end();
        }
        const chunks = [];
        let totalBytes = 0;
        upRes.on('data', (c) => {
          totalBytes += c.length;
          if (totalBytes <= 512 * 1024) chunks.push(c);
        });
        upRes.on('end', () => {
          const buf = Buffer.concat(chunks);
          if (buf.length > 200) {
            if (hindiTtsCache.size >= 150) {
              const oldestKey = hindiTtsCache.keys().next().value;
              if (oldestKey) hindiTtsCache.delete(oldestKey);
            }
            hindiTtsCache.set(rawText, buf);
          }
          res.setHeader('Content-Type', 'audio/mpeg');
          res.setHeader('Cache-Control', 'public, max-age=86400');
          res.setHeader('Access-Control-Allow-Origin', req.hindiTtsSourceOrigin);
          res.setHeader('Vary', 'Origin');
          res.send(buf);
        });
      }
    );
    httpsReq.on('error', () => {
      if (!res.headersSent) res.status(502).end();
    });
    httpsReq.on('timeout', () => {
      httpsReq.destroy();
      if (!res.headersSent) res.status(504).end();
    });
  } catch {
    if (!res.headersSent) res.status(500).end();
  }
});

app.use('/api', (req, res) => {
  res.status(404).json({ error: 'API endpoint not found.' });
});

app.use((err, req, res, next) => {
  if (err && err.type === 'entity.parse.failed') {
    return res.status(400).json({ error: 'Invalid JSON request body.' });
  }
  if (err && (err.type === 'entity.too.large' || err.status === 413)) {
    return res.status(413).json({ error: 'Request is too large.' });
  }
  if (err && err.message && err.message.startsWith('CORS blocked')) {
    return res.status(403).json({ error: err.message });
  }
  console.error('Unhandled error:', err);
  res.status(500).json({ error: 'Internal server error.' });
});

// ----------------------------------------------------------------------------
// 6. START SERVER & CONNECT MONGODB
// ----------------------------------------------------------------------------

process.on('unhandledRejection', (reason) => {
  console.error('Unhandled Promise Rejection:', reason);
});
process.on('uncaughtException', (err) => {
  console.error('Uncaught Exception:', err);
  process.exit(1);
});

async function startServer() {
  const mongoUri = process.env.MONGODB_URI;
  if (!mongoUri) {
    console.error('❌ MONGODB_URI is missing! Set it in .env or Render Environment Variables.');
    process.exit(1);
  }

  try {
    await mongoose.connect(mongoUri);
    console.log('✅ Connected to MongoDB Atlas.');
    // Fail closed if the uniqueness guarantee required for PIN claims cannot be created.
    await CustomerAccount.collection.createIndex({ phone: 1 }, { unique: true });
    await seedDatabaseIfEmpty();
    const adExpirySweep = setInterval(async () => {
      try {
        const result = await AdCampaign.updateMany(
          { isActive: true, isArchived: false, endAt: { $lte: new Date() } },
          { $set: { isActive: false } }
        );
        if (Number(result.modifiedCount || result.nModified || 0) > 0) invalidatePublicReadCache();
      } catch (err) { console.error('Ad campaign expiry sweep failed:', err.message); }
    }, 60 * 1000);
    if (typeof adExpirySweep.unref === 'function') adExpirySweep.unref();

    app.listen(PORT, '0.0.0.0', () => {
      console.log(`🚀 Gaon Rasoi server running on port ${PORT}`);
      console.log(`🔒 Allowed CORS origins: ${allowedOrigins.length ? allowedOrigins.join(', ') : 'localhost only'}`);
    });
  } catch (err) {
    console.error('❌ Failed to start server:', err);
    process.exit(1);
  }
}

if (require.main === module) {
  startServer();
}

module.exports = { app, seedDatabaseIfEmpty, invalidatePublicReadCache };
