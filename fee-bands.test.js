const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');

const source = fs.readFileSync(path.join(__dirname, '..', 'server.js'), 'utf8');
const start = source.indexOf('function normalizeCustomerFeeBands(');
const end = source.indexOf('\nfunction invalidatePublicReadCache(', start);
assert.notEqual(start, -1, 'fee-band normalizer exists in server.js');
assert.notEqual(end, -1, 'fee-band calculator boundary exists in server.js');
const feeFunctions = new Function(`${source.slice(start, end)}; return { normalizeCustomerFeeBands, computeOrderBillCharges };`)();
const { normalizeCustomerFeeBands, computeOrderBillCharges } = feeFunctions;

const band = (minSubtotal, maxSubtotal, platformFee, deliveryFee, packagingFee, handlingFee) => ({
  minSubtotal, maxSubtotal, platformFee, deliveryFee, packagingFee, handlingFee,
});

test('accepts independent, non-overlapping slabs and fee components', () => {
  const result = normalizeCustomerFeeBands([
    band(0, 149, 2, 30, 4, 1),
    band(150, null, 5, 40, 6, 2),
  ]);
  assert.equal(result.ok, true);
  assert.equal(result.bands.length, 2);
});

test('rejects an overlap and a zero delivery fee', () => {
  assert.equal(normalizeCustomerFeeBands([
    band(0, 100, 0, 30, 0, 0),
    band(100, null, 0, 30, 0, 0),
  ]).ok, false);
  assert.equal(normalizeCustomerFeeBands([band(0, null, 0, 0, 0, 0)]).ok, false);
});

test('rejects missing fee fields rather than silently defaulting them', () => {
  const result = normalizeCustomerFeeBands([{ minSubtotal: 0, maxSubtotal: null, deliveryFee: 25 }]);
  assert.equal(result.ok, false);
});

test('calculates selected slab before coupon discount, then adds all four fees', () => {
  const bands = [band(0, 149, 2, 30, 4, 1), band(150, null, 5, 40, 6, 2)];
  const bill = computeOrderBillCharges(200, { feeBands: bands }, { discountAmount: 170 });
  assert.equal(bill.appliedFeeBand.minSubtotal, 150);
  assert.equal(bill.customerPlatformFee, 5);
  assert.equal(bill.deliveryCharge, 40);
  assert.equal(bill.packagingCharge, 6);
  assert.equal(bill.handlingFee, 2);
  assert.equal(bill.totalAmount, 83);
  assert.equal(bill.feeConfigurationMissing, false);
});

test('blocks a subtotal that falls into a gap and blocks missing fee configuration', () => {
  const gapBill = computeOrderBillCharges(105, {
    feeBands: [band(0, 100, 0, 30, 0, 0), band(110, null, 0, 40, 0, 0)],
  });
  assert.equal(gapBill.feeConfigurationMissing, true);
  assert.equal(gapBill.deliveryCharge, 0);

  const emptyBill = computeOrderBillCharges(50, { feeBands: [] });
  assert.equal(emptyBill.feeConfigurationMissing, true);
});
