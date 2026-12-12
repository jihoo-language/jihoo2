const assert = require("node:assert/strict");
const fs = require("node:fs");

const guest = new WebAssembly.Module(fs.readFileSync(process.argv[2]));
const e = new WebAssembly.Instance(guest).exports;
const byte = new Uint8Array(e.memory.buffer, 1024, 1);
const result = x => BigInt.asIntN(64, x);
for (const width of [-8, -16, -32, -64, 8, 16, 32, 64]) {
    const bits = Math.abs(width);
    const wrap = x => (width < 0 ? BigInt.asIntN : BigInt.asUintN)(bits, x);
    const limit = 1n << BigInt(bits - Number(width < 0));
    const min = width < 0 ? -limit : 0n;
    const max = limit - 1n;
    const values = [0n, 1n, -1n, 2n, -3n, min, min + 1n, max, max - 1n, max / 2n];
    for (const a of values.map(wrap)) for (const b of values.map(wrap)) {
        const call = op => e.integer(width, op, a, b, byte.byteOffset);
        for (const [op, exact] of [a + b, a - b, a * b].entries()) {
            byte[0] = 2;
            assert.equal(call(op), result(wrap(exact)));
            assert.equal(byte[0], Number(wrap(exact) !== exact));
        }
        if (b !== 0n) {
            assert.equal(call(3), result(wrap(a / b)));
            assert.equal(call(4), result(wrap(a % b)));
        }
        const shift = b & BigInt(bits - 1);
        assert.equal(call(5), result(wrap(a << shift)));
        assert.equal(call(6), result(wrap(a >> shift)));
        assert.equal(call(7), result(wrap(a * b)));
    }
    const floats = [NaN, Infinity, -Infinity, -3.9, 4.5, Number(min), Number(max), 1e20];
    for (const x of floats) {
        const v = Number.isNaN(x) ? 0n : x >= max ? max : x <= min ? min : BigInt(Math.trunc(x));
        assert.equal(e.saturate(width, x), result(v));
    }
}
assert.equal(e.narrow(-Infinity), -128);
assert.equal(e.narrow(1e20), 127);
assert.equal(e.narrow(NaN), 0);
assert.equal(e.pointer(-1n), 0xffffffffn);
for (const x of [-0, -2.5, 1e200, Number.MIN_VALUE, Infinity, NaN]) {
    assert.equal(e.remainder(x, 0.3), x % 0.3);
}
for (const op of [3, 4]) {
    assert.throws(() => e.integer(-64, op, 1n, 0n, 0), WebAssembly.RuntimeError);
}
const overflow = () => e.integer(-64, 8, -(1n << 63n), -1n, 0);
if (process.argv[3] === "--release") assert.equal(overflow(), -(1n << 63n));
else assert.throws(overflow, WebAssembly.RuntimeError);
console.log("numeric ok");
