#!/usr/bin/env node
// WASI Preview 1 runner for trusted programs. Pass only explicit grants.
// Arguments following the module are always passed through to the guest.
const fs = require("node:fs");
const { WASI } = require("node:wasi");

function usage() {
    console.error("usage: wasi.cjs [--dir GUEST=HOST] [--env NAME=VALUE] [--] program.wasm [args...]");
    process.exit(2);
}

const args = process.argv.slice(2);
const env = Object.create(null);
const preopens = Object.create(null);
while (args[0]?.startsWith("--")) {
    const flag = args.shift();
    if (flag === "--") break;
    if ((flag !== "--dir" && flag !== "--env") || !args.length) usage();
    const spec = args.shift();
    const split = spec.indexOf("=");
    if (split < 1 || (flag === "--dir" && split === spec.length - 1)) usage();
    const table = flag === "--dir" ? preopens : env;
    table[spec.slice(0, split)] = spec.slice(split + 1);
}
if (!args.length) usage();
const wasi = new WASI({ version: "preview1", args, env, preopens });
const moduleBytes = fs.readFileSync(args[0]);
const instance = new WebAssembly.Instance(new WebAssembly.Module(moduleBytes), wasi.getImportObject());
process.exitCode = wasi.start(instance);
