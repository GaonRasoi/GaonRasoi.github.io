const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');

const source = fs.readFileSync(path.join(__dirname, '..', 'server.js'), 'utf8');
const start = source.indexOf('const CUSTOMER_FEE_COMPONENTS =');
const end = source.indexOf('\nfunction invalidatePublicReadCache(', start);
assert.notEqual(start, -1, 'global six-component customer fee rules exist');
assert.notEqual(end, -1, 'fee calculator boundary exists');
const feeFunctions = new Function(`${source.slice(start, end)}; return { normalizeCustomerFeeBands, normalizeCustomerFeeDisplayGroups, buildCustomerFeeItems, computeOrderBillCharges };`)();
const { normalizeCustomerFeeBands, normalizeCustomerFeeDisplayGroups, buildCustomerFeeItems, computeOrderBillCharges } = feeFunctions;
const band = (minSubtotal, maxSubtotal, overrides = {}) => ({
  minSubtotal, maxSubtotal,
  deliveryFee: 0, platformFee: 0, packagingFee: 0, handlingFee: 0, gstFee: 0, otherFee: 0,
  ...overrides,
});

test('accepts six separately configurable customer-fee components in global subtotal bands', () => {
  const bands = [
    band(0, 149, { deliveryFee: 20, platformFee: 2, packagingFee: 3, handlingFee: 1, gstFee: 5, otherFee: 4 }),
    band(150, null, { deliveryFee: 30, platformFee: 4, packagingFee: 5, handlingFee: 2, gstFee: 7, otherFee: 6 }),
  ];
  const result = normalizeCustomerFeeBands(bands);
  assert.equal(result.ok, true);
  assert.deepEqual(result.bands, bands);
});

test('rejects overlapping ranges, negative values, missing categories and non-integer amounts', () => {
  assert.equal(normalizeCustomerFeeBands([band(0, 100), band(100, null)]).ok, false);
  assert.equal(normalizeCustomerFeeBands([band(-1, null)]).ok, false);
  assert.equal(normalizeCustomerFeeBands([band(0, null, { gstFee: -1 })]).ok, false);
  assert.equal(normalizeCustomerFeeBands([{ minSubtotal: 0, maxSubtotal: null, deliveryFee: 20 }]).ok, false);
  assert.equal(normalizeCustomerFeeBands([band(0, null, { otherFee: 1.5 })]).ok, false);
});

test('selects subtotal range before coupon, calculates all six fees and final payable amount', () => {
  const bands = [band(0, 149, { deliveryFee: 20 }), band(150, null, { deliveryFee: 30, platformFee: 4, packagingFee: 5, handlingFee: 2, gstFee: 7, otherFee: 6 })];
  const bill = computeOrderBillCharges(200, { customerFeeBands: bands }, { discountAmount: 170 });
  assert.equal(bill.appliedFeeBand.minSubtotal, 150);
  assert.deepEqual([bill.deliveryCharge, bill.customerPlatformFee, bill.packagingCharge, bill.handlingFee, bill.gstFee, bill.otherFee], [30, 4, 5, 2, 7, 6]);
  assert.equal(bill.customerFee, 54);
  assert.equal(bill.totalAmount, 84);
  assert.equal(bill.feeConfigurationMissing, false);
});

test('groups selected charges under the admin label and leaves other categories itemized', () => {
  const groups = normalizeCustomerFeeDisplayGroups([{ labelHi: 'पैकेजिंग व हैंडलिंग शुल्क', labelEn: 'Packaging & Handling', components: ['packagingFee', 'handlingFee'] }]);
  assert.equal(groups.ok, true);
  const items = buildCustomerFeeItems({ deliveryFee: 10, platformFee: 3, packagingFee: 4, handlingFee: 2, gstFee: 5, otherFee: 1 }, groups.groups, 'अन्य शुल्क', 'Other Charges');
  assert.deepEqual(items.map((x) => [x.labelHi, x.amount]), [
    ['पैकेजिंग व हैंडलिंग शुल्क', 6], ['डिलीवरी पार्टनर शुल्क', 10], ['प्लेटफ़ॉर्म शुल्क', 3], ['जीएसटी', 5], ['अन्य शुल्क', 1],
  ]);
});

test('rejects duplicate or incomplete display groups and custom labels are validated', () => {
  assert.equal(normalizeCustomerFeeDisplayGroups([{ labelHi: 'एक', labelEn: 'One', components: ['deliveryFee'] }]).ok, false);
  assert.equal(normalizeCustomerFeeDisplayGroups([
    { labelHi: 'पहला', labelEn: 'First', components: ['deliveryFee', 'platformFee'] },
    { labelHi: 'दूसरा', labelEn: 'Second', components: ['platformFee', 'gstFee'] },
  ]).ok, false);
  assert.equal(normalizeCustomerFeeDisplayGroups([{ labelHi: '', labelEn: 'Group', components: ['deliveryFee', 'platformFee'] }]).ok, false);
});

test('includes range endpoints, blocks gaps and keeps an unconfigured global fee schedule closed', () => {
  const bands = [band(0, 100, { deliveryFee: 12 }), band(110, null, { deliveryFee: 25 })];
  assert.equal(computeOrderBillCharges(100, { customerFeeBands: bands }).customerFee, 12);
  assert.equal(computeOrderBillCharges(110, { customerFeeBands: bands }).customerFee, 25);
  assert.equal(computeOrderBillCharges(105, { customerFeeBands: bands }).feeConfigurationMissing, true);
  assert.equal(computeOrderBillCharges(50, { customerFeeBands: [] }).feeConfigurationMissing, true);
});
