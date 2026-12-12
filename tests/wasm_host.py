"""Build the compiler for WASI and compare its output with the Linux host."""

import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile


def test(compiler, directory, selfhost):
    node = shutil.which("node")
    if not node:
        raise SystemExit("tests/wasm_host.py needs Node.js 24 on PATH")
    env = dict(os.environ, NODE_NO_WARNINGS="1", JIHOO_PATH="lib")
    for key in ("JIHOO_BACKEND", "JIHOO_CC", "JIHOO_LD", "JIHOO_LINKER", "JIHOO_CACHE_DIR"):
        env.pop(key, None)

    def run(*args, status=0):
        result = subprocess.run(args, env=env, capture_output=True, timeout=600)
        assert result.returncode == status, (args, result.returncode, result.stderr)
        return result

    runner = (node, "scripts/wasi.cjs")
    # Exercise frame allocation under the default 1 MiB linear stack.
    flags = ("build", "--target", "wasm32", "--release", "compiler/main.jh")
    stage1 = directory / "stage1.wasm"
    run(compiler, *flags, "-o", stage1)

    def guest(*args, status=0):
        return run(*runner, "--dir", f".={directory}", "--dir", f"lib={Path('lib').resolve()}",
                   "--dir", f"compiler={Path('compiler').resolve()}", "--env", "JIHOO_PATH=lib",
                   stage1, *args, status=status)

    assert guest("--version").stdout == run(compiler, "--version").stdout
    src = directory / "hello.jh"
    src.write_text('fn main() { println("hello from WASI") }\n')
    expected = b"hello from WASI\n"
    manifest = json.loads(guest("deps", "--manifest", src.name).stdout)
    assert (manifest["target"], manifest["profile"]) == ("wasm32", "wasi")
    assert b"child processes" in guest("run", src.name, status=2).stderr
    assert b"external clang" in guest("emit-obj", src.name, status=1).stderr
    assert b"WebAssembly" in guest("build", "--time-passes", src.name).stderr
    assert run(*runner, directory / "hello.wasm").stdout == expected
    native = directory / "native"
    run(compiler, "build", "--target", "wasm32", src, "-o", native)
    assert native.read_bytes() == (directory / "hello.wasm").read_bytes()
    for arch in ("x86_64", "aarch64"):
        flags_elf = ("build", "--freestanding", "--target", arch)
        run(compiler, *flags_elf, src, "-o", native)
        elf = directory / f"hello-{arch}"
        guest(*flags_elf, src.name, "-o", elf.name)
        assert elf.read_bytes() == native.read_bytes(), arch
        if arch == platform.machine():
            elf.chmod(0o700)
            assert run(elf).stdout == expected
    print("WASI compiler matches Linux output for wasm32, x86_64 and aarch64", flush=True)
    if selfhost:
        step = guest(*flags, "--time-passes", "-o", "stage2.wasm")
        print(step.stderr.decode(), end="")
        assert stage1.read_bytes() == (directory / "stage2.wasm").read_bytes()
        print("WASI stages are byte-identical")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--selfhost", action="store_true", help="recompile the compiler inside WASI")
    args = parser.parse_args()
    # Keep the guest preopens visible to Node on both sides of a Graft shell.
    work = Path("out").resolve()
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work, prefix="jihoo-wasm-host-") as tmp:
        test(args.compiler, Path(tmp), args.selfhost)
