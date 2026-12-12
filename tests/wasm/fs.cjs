// Run the same guest with several different explicit preopen sets.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { WASI } = require("node:wasi");

const guest = new WebAssembly.Module(fs.readFileSync(process.argv[2]));

function run(args, preopens, grants = []) {
    const wasi = new WASI({ version: "preview1", args, preopens, returnOnExit: true });
    const host = wasi.getImportObject().wasi_snapshot_preview1;
    const imports = { ...host };
    const view = () => new DataView(instance.exports.memory.buffer);
    const finished = new Set();
    imports.fd_readdir = (fd, ptr, n, cookie, used) => {
        assert(!finished.has(fd), "read beyond the final short directory buffer");
        const rc = host.fd_readdir(fd, ptr, n, cookie, used);
        if (rc === 0 && view().getUint32(used, true) < n) finished.add(fd);
        return rc;
    };
    imports.fd_close = fd => {
        finished.delete(fd);
        return host.fd_close(fd);
    };
    if (grants.length) {
        // Restrict each preopen to its assigned inheriting rights.
        imports.fd_fdstat_get = (fd, ptr) => {
            const rc = host.fd_fdstat_get(fd, ptr);
            const grant = grants[fd - 3];
            if (rc === 0 && grant !== undefined) view().setBigUint64(ptr + 16, grant, true);
            return rc;
        };
        imports.path_open = (fd, flags, ptr, n, oflags, rights, inheriting, mode, result) => {
            assert.equal(rights & ~grants[fd - 3], 0n);
            assert.equal(inheriting, 0n);
            return host.path_open(fd, flags, ptr, n, oflags, rights, inheriting, mode, result);
        };
        // Simulate interruption followed by a series of partial transfers.
        for (const name of ["fd_read", "fd_write"]) {
            let interrupted = false;
            imports[name] = (fd, iov, count, done) => {
                if (fd < 3) return host[name](fd, iov, count, done);
                if (!interrupted) {
                    interrupted = true;
                    return 27;
                }
                const memory = view();
                const len = memory.getUint32(iov + 4, true);
                memory.setUint32(iov + 4, Math.min(len, 2), true);
                const rc = host[name](fd, iov, count, done);
                memory.setUint32(iov + 4, len, true);
                return rc;
            };
        }
    }
    const instance = new WebAssembly.Instance(guest, { wasi_snapshot_preview1: imports });
    assert.equal(wasi.start(instance), 0);
    assert.equal(finished.size, 0, "all directory streams closed");
}

run(["fs.wasm"], {});
const root = fs.mkdtempSync(path.join(os.tmpdir(), "jihoo-wasi-fs-"));
try {
    const outer = path.join(root, "outer");
    const inner = path.join(root, "inner");
    const local = path.join(root, "local");
    for (const dir of [outer, inner, local]) fs.mkdirSync(dir);
    run(["fs.wasm", "mounted"], { "/data": outer, "/data/nested": inner, ".": local });
    assert.deepEqual(fs.readdirSync(outer), ["marker"]);
    assert.deepEqual(fs.readdirSync(inner), ["marker"]);
    assert.deepEqual(fs.readdirSync(local), ["relative"]);
    assert.equal(fs.readFileSync(path.join(outer, "marker"), "utf8"), "outer");
    assert.equal(fs.readFileSync(path.join(inner, "marker"), "utf8"), "inner");
    assert.equal(fs.readFileSync(path.join(local, "relative"), "utf8"), "onetwo");
    run(["fs.wasm", "roots"], { "/": outer, "/nested": inner, "./assets/": inner });
    run(["fs.wasm", "restricted"],
        { "/read": outer, "/list": inner, "/write": local, "/none": outer },
        [2n, 16384n, 64n, 0n]);
    assert.equal(fs.readFileSync(path.join(outer, "marker"), "utf8"), "outer");
    assert.equal(fs.readFileSync(path.join(local, "relative"), "utf8"), "onetwothree");
} finally {
    fs.rmSync(root, { recursive: true, force: true });
}
