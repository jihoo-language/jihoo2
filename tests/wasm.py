"""Exercise the wasm32 driver, WASI command runtime and library exports."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def run(command, env, status=0, data=b""):
    result = subprocess.run(command, env=env, input=data, capture_output=True, timeout=60)
    assert result.returncode == status, (command, result)
    return result


def test(compiler, directory):
    scratch = directory / "tmp"
    scratch.mkdir()
    env = dict(os.environ, TMPDIR=str(scratch), NODE_NO_WARNINGS="1",
               JIHOO_WASM_RUNNER=str(Path("scripts/wasi.cjs").resolve()))

    env.pop("JIHOO_BACKEND", None)
    compat = env.get("JIHOO_COMPAT") == "1"

    def compile(command, *args, status=0, data=b""):
        return run([compiler, command, "--target", "wasm32", *args], env, status, data)

    src = "tests/wasm/command.jh"
    manifest = json.loads(compile("deps", "--manifest", src).stdout)
    assert (manifest["target"], manifest["profile"]) == ("wasm32", "wasi")
    assert any(m["path"].endswith("/sys.wasm32.jh") for m in manifest["modules"])
    assert not any(m["path"].endswith("/libc.jh") for m in manifest["modules"])
    cmd = directory / "command.wasm"
    debug = ["-g", "--keep-ll"] if compat else []
    compile("build", *debug, "--wasm-stack-size", "2097152", src, "-o", cmd)
    assert cmd.read_bytes().startswith(b"\0asm\x01\0\0\0")
    assert b"_start" in cmd.read_bytes() and b"wasi_snapshot_preview1" in cmd.read_bytes()
    if compat:
        ir = cmd.with_suffix(".ll").read_bytes()
        assert b'target triple = "wasm32-unknown-wasip1"' in ir and b"module asm" not in ir
        assert b"@_start" in ir and b"wasi_snapshot_preview1" in ir
        obj = directory / "exports.o"
        compile("emit-obj", "--lib", "tests/wasm/library.jh", "-o", obj)
        assert obj.read_bytes().startswith(b"\0asm") and b"linking" in obj.read_bytes()
    library = directory / "exports.wasm"
    compile("build", "--lib", "tests/wasm/library.jh", "-o", library)
    assert library.read_bytes().startswith(b"\0asm")
    for source in ["examples/uefi.jh", "examples/freestanding.jh"]:
        assert b"wasm32 selects WASI" in compile("check", source, status=1).stderr
    syscall = directory / "syscall.jh"
    syscall.write_text("fn main() { unsafe { syscall(0) } }\n")
    assert b"not available on wasm32" in compile("check", syscall, status=1).stderr
    for flag in ("-pie", "--sanitize=address", "-mno-red-zone", "-mgeneral-regs-only"):
        compile("build", flag, src, "-o", cmd, status=2 if flag.startswith("-m") else 1)
    if compat:
        abi = directory / "abi.wasm"
        compile("build", "tests/wasm/abi.jh", "tests/wasm/abi.c", "-o", abi)
    huge = directory / "oversize.jh"
    huge.write_text("fn main() { println(size_of([i64; 268435456])) }\n")
    assert b"2147483647 bytes" in compile("check", huge, status=1).stderr
    huge.write_text(
        "static A: [u8; 2147483647] = zeroed([u8; 2147483647])\n"
        "static B: [u8; 2147483647] = zeroed([u8; 2147483647])\n"
        "fn main() { unsafe { println(A[3] + B[1]) } }\n"
    )
    assert b"4 GiB address space" in compile("build", huge, "-o", cmd, status=1).stderr
    for size in ("0", "17", "4294967296", "many"):
        compile("build", "--wasm-stack-size", size, src, "-o", cmd, status=2)
    stack = directory / "stack.wasm"
    compile("build", "--lib", "--wasm-stack-size", "65536", "tests/wasm/stack.jh", "-o", stack)
    assert b"stack frame exceeds" in compile(
        "build", "--lib", "--wasm-stack-size", "256", "tests/wasm/stack.jh",
        "-o", stack, status=1).stderr
    statics = directory / "statics.wasm"
    compile("build", "tests/wasm/statics.jh", "-o", statics)
    assert statics.stat().st_size < 65536
    bare = dict(env, PATH="/no-tools", JIHOO_CC="/no-clang", JIHOO_LD="/no-ld")
    direct = directory / "direct.wasm"
    run([str(Path(compiler).resolve()), "build", "--target", "wasm32-wasip1",
         src, "-o", direct], bare)
    assert direct.read_bytes().startswith(b"\0asm")
    assert not list(scratch.iterdir())

    node = shutil.which("node")
    if not node:
        raise SystemExit("WASI execution checks require Node.js 24 on PATH")
    run([node, "-e", """
        const assert = require('node:assert/strict');
        const mod = new WebAssembly.Module(require('node:fs').readFileSync(process.argv[1]));
        assert.deepEqual(WebAssembly.Module.imports(mod), []);
        const e = new WebAssembly.Instance(mod).exports;
        assert.deepEqual(Object.keys(e).sort(), ['add', 'memory', 'sum']);
        assert.equal(e.add(-7, 49), 42);
        new Uint8Array(e.memory.buffer).set([2, 8, 32], 1024);
        assert.equal(e.sum(1024, 3), 42n);
        assert.throws(() => e.add(2147483647, 1), WebAssembly.RuntimeError);
    """, library], env)
    assert run([node, "scripts/wasi.cjs", statics], env).stdout == b"statics ok\n"
    run([node, "-e", """
        const assert = require('node:assert/strict');
        const mod = new WebAssembly.Module(require('node:fs').readFileSync(process.argv[1]));
        const e = new WebAssembly.Instance(mod).exports;
        assert.equal(e.memory.buffer.byteLength, 131072);
        assert.equal(e.sum(6), 21);
        assert.throws(() => e.sum(512), WebAssembly.RuntimeError);
        for (let i = 0; i < 64; i++) {
            assert.throws(() => e.checked(2147483647), WebAssembly.RuntimeError);
            assert.equal(e.checked(i), i + 1);
        }
        assert.equal(e.sum(6), 21);
    """, stack], env)
    result = run([node, "-e", """
        const { WASI } = require('node:wasi');
        const wasi = new WASI({ version: 'preview1', args: ['test', '서울'],
                               env: {JIHOO_WASI_TEST: 'yes'} });
        const m = new WebAssembly.Module(require('node:fs').readFileSync(process.argv[1]));
        const instance = new WebAssembly.Instance(m, wasi.getImportObject());
        require('node:assert/strict').ok(instance.exports.memory.buffer.byteLength >= 2097152);
        process.exitCode = wasi.start(instance);
    """, cmd], env, 17, b"hello\n")
    assert result.stdout == "서울\nyes\nhello\n".encode(), result
    explicit = run([node, "scripts/wasi.cjs", "--env", "JIHOO_WASI_TEST=a=b", direct,
                    "--dir", "ignored"], env, 17, b"data\n")
    assert explicit.stdout == b"--dir\na=b\ndata\n", explicit
    if compat:
        assert run([node, "scripts/wasi.cjs", abi], env).stdout == b"wasm32 C ABI passed\n"
    result = compile("run", src, "--", "arg", status=17, data=b"ok\n")
    assert result.stdout == b"arg\nempty\nok\n", result
    assert b"2 passed" in compile("test", "tests/test/filter.jh", "--", "map").stdout
    for case in ("comptime_heap", "dyn_traits", "dyn_closures", "int128_runtime", "float_show",
                 "basics", "loops", "match_views", "enums", "borrows_ok", "array_drop",
                 "static_none", "static_init", "static_null", "ffi_strings", "trig",
                 "quantum_circuit"):
        source = Path("tests/run") / f"{case}.jh"
        expected = b"".join(line + b"\n" for line in re.findall(
            rb"^[ \t]*//> ?(.*)$", source.read_bytes(), re.MULTILINE))
        result = compile("run", source)
        assert result.stdout == expected and not result.stderr, (case, result)
    assert compile("run", "tests/wasm/allocator.jh").stdout == b"allocator ok\n"
    for backend in (("wasm", "clang") if compat else ("wasm",)):
        env["JIHOO_BACKEND"] = backend
        assert compile("run", "-O0", "tests/wasm/wide.jh").stdout == b"wide integers passed\n"
        artifact = directory / f"{backend}.wasm"
        compile("build", "--lib", "tests/wasm/export_abi.jh", "-o", artifact)
        assert run([node, "tests/wasm/export_abi.cjs", artifact], env).stdout == b"export ABI ok\n"
        compile("build", "tests/wasm/fs.jh", "-o", artifact)
        result = run([node, "tests/wasm/fs.cjs", artifact], env)
        assert result.stdout == b"no preopens ok\npreopens ok\n", result
        for flags in ([], ["--release"]):
            compile("build", "--lib", "tests/wasm/numeric.jh", *flags, "-o", artifact)
            assert run([node, "tests/wasm/numeric.cjs", artifact, *flags], env).stdout == b"numeric ok\n"
    env["JIHOO_BACKEND"] = "wasm"
    assert b"standalone" in compile("build", src, "-g", status=1).stderr
    env["JIHOO_WASM_RUNNER"] = "/no-such-wasm-runner"
    assert b"cannot run" in compile("test", "tests/test/filter.jh", "--", "map", status=1).stderr
    assert not list(scratch.iterdir())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True)
    work = Path("out").resolve()
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work, prefix="jihoo-wasm-") as tmp:
        test(parser.parse_args().compiler, Path(tmp))
