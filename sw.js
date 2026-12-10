/* ============================================================================
 * HAATLO (हाटलो) — LIFETIME 24x7 LOCK-SCREEN WEB PUSH & PWA SERVICE WORKER (sw.js v5)
 * - Receives encrypted RFC 8291 VAPID pushes even when phone is locked, logged out,
 *   or unopened for 10+ days!
 * - Persists Lifetime Soundbox Pulse Token in IndexedDB (`gr_sw_push_ctx`) so if
 *   FCM/Chrome ever rotates the push endpoint (`pushsubscriptionchange`) days later
 *   with zero open tabs, the Service Worker auto-resubscribes on the spot!
 * ============================================================================ */

const SW_VERSION = 'haatlo-sw-v7-soundbox-20261210';
const DEFAULT_API_BASE_URL = 'https://gaonrasoi-github-io.onrender.com';
const DB_NAME = 'gaonrasoi_sw_lifetime_db';
const STORE_NAME = 'push_ctx';

function openCtxDb() {
  return new Promise((resolve, reject) => {
    try {
      const req = indexedDB.open(DB_NAME, 1);
      req.onupgradeneeded = () => {
        const db = req.result;
        if (!db.objectStoreNames.contains(STORE_NAME)) {
          db.createObjectStore(STORE_NAME);
        }
      };
      req.onsuccess = () => resolve(req.result);
      req.onerror = () => reject(req.error);
    } catch (e) {
      reject(e);
    }
  });
}

async function savePushCtx(ctx) {
  try {
    const db = await openCtxDb();
    await new Promise((resolve, reject) => {
      const tx = db.transaction(STORE_NAME, 'readwrite');
      tx.objectStore(STORE_NAME).put(ctx, 'lifetime');
      tx.oncomplete = () => resolve();
      tx.onerror = () => reject(tx.error);
    });
    db.close();
  } catch {}
}

async function loadPushCtx() {
  try {
    const db = await openCtxDb();
    const res = await new Promise((resolve) => {
      const tx = db.transaction(STORE_NAME, 'readonly');
      const g = tx.objectStore(STORE_NAME).get('lifetime');
      g.onsuccess = () => resolve(g.result || null);
      g.onerror = () => resolve(null);
    });
    db.close();
    return res;
  } catch {
    return null;
  }
}

function urlBase64ToUint8Array(base64String) {
  const padding = '='.repeat((4 - (base64String.length % 4)) % 4);
  const base64 = (base64String + padding).replace(/-/g, '+').replace(/_/g, '/');
  const rawData = atob(base64);
  const outputArray = new Uint8Array(rawData.length);
  for (let i = 0; i < rawData.length; ++i) {
    outputArray[i] = rawData.charCodeAt(i);
  }
  return outputArray;
}

self.addEventListener('install', () => {
  self.skipWaiting();
});

self.addEventListener('activate', (event) => {
  event.waitUntil(self.clients.claim());
});

self.addEventListener('message', (event) => {
  const d = (event && event.data) || {};
  if (d && d.__grSyncPushContext) {
    event.waitUntil(
      savePushCtx({
        apiBaseUrl: d.apiBaseUrl || DEFAULT_API_BASE_URL,
        vapidPublicKey: d.vapidPublicKey || '',
        role: d.role || '',
        pulseToken: d.pulseToken || '',
        shopId: d.shopId || '',
        updatedAt: Date.now(),
      })
    );
  }
});

// Auto-heal FCM/Chrome push subscription rotation even after 10+ unopened days!
self.addEventListener('pushsubscriptionchange', (event) => {
  event.waitUntil(
    (async () => {
      try {
        const ctx = (await loadPushCtx()) || {};
        const apiBase = ctx.apiBaseUrl || DEFAULT_API_BASE_URL;
        let pubKey = ctx.vapidPublicKey || '';
        if (!pubKey) {
          const pkRes = await fetch(`${apiBase}/api/push/public-key`).then((r) => (r.ok ? r.json() : null));
          pubKey = (pkRes && pkRes.publicKey) || '';
        }
        const appServerKey =
          (event.oldSubscription && event.oldSubscription.options && event.oldSubscription.options.applicationServerKey) ||
          (pubKey ? urlBase64ToUint8Array(pubKey) : null);
        if (!appServerKey) return;

        const newSub = await self.registration.pushManager.subscribe({
          userVisibleOnly: true,
          applicationServerKey: appServerKey,
        });

        const headers = { 'Content-Type': 'application/json' };
        if (ctx.pulseToken) {
          headers['Authorization'] = `Bearer ${ctx.pulseToken}`;
        }

        await fetch(`${apiBase}/api/push/subscribe`, {
          method: 'POST',
          headers,
          body: JSON.stringify({
            subscription: newSub.toJSON(),
            role: ctx.role || undefined,
            shopId: ctx.shopId || '',
          }),
        });
      } catch {}
    })()
  );
});

const ICON_SVG_DATA_URI =
  "data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 192 192'%3E%3Crect width='192' height='192' rx='44' fill='%23ea580c'/%3E%3Ccircle cx='96' cy='96' r='68' fill='%23fff7ed'/%3E%3Ctext x='50%25' y='56%25' dominant-baseline='middle' text-anchor='middle' font-size='86'%3E%F0%9F%9B%8D%EF%B8%8F%3C/text%3E%3C/svg%3E";

self.addEventListener('push', (event) => {
  let payload = {
    type: 'GENERAL',
    title: '🛍️ हाटलो (HaatLo) अपडेट',
    body: 'आपके लिए एक नया अपडेट आया है — खोलकर देखें!',
    url: './',
    tag: '',
    requireInteraction: false,
    amount: 0,
    orderNumber: '',
    voiceTextHi: '',
    vibrate: [500, 150, 500],
  };

  if (event.data) {
    try {
      const parsed = event.data.json();
      if (parsed && typeof parsed === 'object') {
        payload = { ...payload, ...parsed };
      }
    } catch {
      try {
        payload.body = event.data.text() || payload.body;
      } catch {}
    }
  }

  const isUrgentAlarm =
    payload.type === 'NEW_ORDER' ||
    payload.type === 'RIDER_ORDER' ||
    payload.type === 'DELIVERY_ALERT';

  const actions =
    payload.type === 'NEW_ORDER'
      ? [{ action: 'accept_now', title: '📦 अभी खोलकर स्वीकार करें' }]
      : payload.type === 'RIDER_ORDER'
      ? [{ action: 'deliver_now', title: '🛵 अभी खोलकर डिलीवरी देखें' }]
      : [];

  // Unique tag for urgent order alarms prevents Android Chrome's notification-coalescing cooldown from muting sound!
  const uniqueTag = isUrgentAlarm
    ? `${payload.tag || payload.type}-${Date.now()}`
    : payload.tag || `gr-${Date.now()}`;

  const notifOptions = {
    body: payload.body,
    icon: ICON_SVG_DATA_URI,
    tag: uniqueTag,
    silent: false,
    renotify: true,
    timestamp: Date.now(),
    requireInteraction: Boolean(payload.requireInteraction || isUrgentAlarm),
    vibrate: isUrgentAlarm
      ? [900, 160, 900, 160, 1100, 180, 1300, 180, 1300]
      : Array.isArray(payload.vibrate)
      ? payload.vibrate
      : [400, 120, 400],
    actions,
    data: {
      url: payload.url || './',
      type: payload.type || 'GENERAL',
      amount: Number(payload.amount || 0),
      orderNumber: payload.orderNumber || '',
      voiceTextHi: payload.voiceTextHi || '',
      couponCode: payload.couponCode || '',
    },
  };

  event.waitUntil(
    Promise.all([
      self.registration.showNotification(payload.title || '🛍️ हाटलो (HaatLo)', notifOptions),
      self.clients
        .matchAll({ type: 'window', includeUncontrolled: true })
        .then((clientList) => {
          for (const client of clientList) {
            try {
              client.postMessage({ __grPushEvent: true, payload });
            } catch {}
          }
        })
        .catch(() => {}),
    ])
  );
});

self.addEventListener('notificationclick', (event) => {
  event.notification.close();
  const data = (event.notification && event.notification.data) || {};
  let relUrl = data.url || './';
  if (data.amount && (data.type === 'NEW_ORDER' || data.type === 'RIDER_ORDER')) {
    const sep = relUrl.includes('?') ? '&' : '?';
    relUrl = `${relUrl}${sep}voiceAmt=${encodeURIComponent(data.amount)}&voiceRole=${encodeURIComponent(data.type)}`;
  }
  const targetUrl = new URL(relUrl, self.location.origin).href;

  event.waitUntil(
    self.clients.matchAll({ type: 'window', includeUncontrolled: true }).then((windowClients) => {
      for (const client of windowClients) {
        if (client.url && client.url.startsWith(self.location.origin) && 'focus' in client) {
          try {
            client.postMessage({ __grNotificationClicked: true, data });
          } catch {}
          return client.focus();
        }
      }
      if (self.clients.openWindow) {
        return self.clients.openWindow(targetUrl);
      }
      return null;
    })
  );
});
