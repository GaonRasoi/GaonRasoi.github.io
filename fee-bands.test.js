const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');

const source = fs.readFileSync(path.join(__dirname, '..', 'server.js'), 'utf8');
const start = source.indexOf('function normalizeCustomerFeeBands(');
const end = source.indexOf('\nfunction invalidatePublicReadCache(', start);
assert.notEqual(start, -1, 'global customer fee validator exists in server.js');
assert.notEqual(end, -1, 'fee calculator boundary exists in server.js');
const feeFunctions = new Function(`${source.slice(start, end)}; return { normalizeCustomerFeeBands, computeOrderBillCharges };`)();
const { normalizeCustomerFeeBands, computeOrderBillCharges } = feeFunctions;

const band = (minSubtotal, maxSubtotal, fee) => ({ minSubtotal, maxSubtotal, fee });

test('accepts simple, non-overlapping global customer fee ranges', () => {
  const result = normalizeCustomerFeeBands([
    band(0, 149, 20),
    band(150, null, 30),
  ]);
  assert.equal(result.ok, true);
  assert.deepEqual(result.bands, [band(0, 149, 20), band(150, null, 30)]);
});

test('rejects overlapping, negative, and incomplete ranges or fee values', () => {
  assert.equal(normalizeCustomerFeeBands([band(0, 100, 20), band(100, null, 30)]).ok, false);
  assert.equal(normalizeCustomerFeeBands([band(-1, 100, 20)]).ok, false);
  assert.equal(normalizeCustomerFeeBands([band(0, null, -1)]).ok, false);
  assert.equal(normalizeCustomerFeeBands([{ minSubtotal: 0, maxSubtotal: null }]).ok, false);
});

test('selects the slab from the pre-coupon subtotal and adds one customer fee', () => {
  const bands = [band(0, 149, 20), band(150, null, 30)];
  const bill = computeOrderBillCharges(200, { customerFeeBands: bands }, { discountAmount: 170 });
  assert.equal(bill.appliedFeeBand.minSubtotal, 150);
  assert.equal(bill.customerFee, 30);
  assert.equal(bill.deliveryCharge, 0);
  assert.equal(bill.totalAmount, 60);
  assert.equal(bill.feeConfigurationMissing, false);
});

test('treats range endpoints inclusively and blocks gaps or missing global setup', () => {
  const bands = [band(0, 100, 12), band(110, null, 25)];
  assert.equal(computeOrderBillCharges(100, { customerFeeBands: bands }).customerFee, 12);
  assert.equal(computeOrderBillCharges(110, { customerFeeBands: bands }).customerFee, 25);
  assert.equal(computeOrderBillCharges(105, { customerFeeBands: bands }).feeConfigurationMissing, true);
  assert.equal(computeOrderBillCharges(50, { customerFeeBands: [] }).feeConfigurationMissing, true);
});
