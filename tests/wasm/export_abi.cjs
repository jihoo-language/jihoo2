const assert = require("node:assert/strict");
const fs = require("node:fs");

const guest = new WebAssembly.Module(fs.readFileSync(process.argv[2]));
const e = new WebAssembly.Instance(guest).exports;
const data = new DataView(e.memory.buffer);
assert.equal(e.ignored.length, 1);
assert.equal(e.ignored(73), 73);
assert.equal(e.empty.length, 0);
assert.equal(e.empty(), undefined);

// The upper bits of a wrapped byte or short are unspecified in the C ABI.
assert.equal(e.flip(0) & 1, 1);
assert.equal(e.flip(1) & 1, 0);
assert.equal(e.negate(250) & 255, 6);
assert.equal(e.negate(7) & 255, 249);
assert.equal(e.small(65530) & 65535, 65533);
assert.equal(e.pointer(1024), 1024);
assert.equal(e.sample(3.5), 3.75);
assert.equal(e.big(1n << 62n, 1n << 62n), -(1n << 63n));

// Repeated calls must release the wrapper's aligned stack temporaries.
assert.equal(e.combine.length, 5);
for (let i = 0; i < 70000; i++) {
    assert.equal(e.combine(255, 3.75, 65528, 45n, 2.25), 42);
}

// Both indirect parameters and the leading result pointer use byte offsets.
data.setInt32(1024, 13, true);
data.setInt32(1028, 24, true);
data.setUint8(1040, 9);
assert.equal(e.pair.length, 4);
assert.equal(e.pair(1056, 1024, 29, 1040), undefined);
assert.equal(data.getInt32(1056, true), 42);
assert.equal(data.getInt32(1060, true), 15);
assert.equal(data.getInt32(1024, true), 13);
e.padded(1056, 1040);
assert.equal(data.getUint8(1056), 10);

// A 128-bit parameter occupies two registers, low half first.
for (const f of [e.wide, e.plain]) {
    assert.equal(f.length, 3);
    assert.equal(f(1056, 0x123456789abcdefn, -77n), undefined);
    assert.equal(data.getBigInt64(1056, true), 0x123456789abcdefn);
    assert.equal(data.getBigInt64(1064, true), -77n);
}
e.constant(1056);
assert.equal(data.getBigInt64(1056, true), -17n);
assert.equal(data.getBigInt64(1064, true), -1n);
console.log("export ABI ok");
