#!/usr/bin/env python3
"""Exercise the optional driver boundary without LLVM or any external tools."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
HELLO = ROOT / "examples/hello.jh"
EXPECTED = b"Hello, jihoo!\n"
MISSING = "/no-libLLVM.so"


def run(binary, *args, status=0, **env):
    settings = {"PATH": "/no-tools", "LC_ALL": "C", "JIHOO_PATH": str(ROOT / "lib"),
                "JIHOO_LLVM": MISSING, "JIHOO_THREADS": "1", **env}
    result = subprocess.run([binary, *args], env=settings, capture_output=True, timeout=60)
    assert result.returncode == status, (args, result.returncode, result.stderr)
    if status == 0:
        assert not result.stderr, (args, result.stderr)
    return result.stderr if status else result.stdout


def check(compiler, work):
    # Install the native compiler by itself first. A symlink would find
    # the original binary's sibling and miss the standalone case.
    native = work / "jihoo"
    compat = work / "jihoo-compat"
    alias = work / "jihoo-llvm"
    shutil.copy(compiler, native)
    deps = run(native, "deps", ROOT / "compiler/main.jh").decode().splitlines()
    assert not any("/extras/llvm/" in name for name in deps), deps
    assert run(native, "run", HELLO) == EXPECTED
    assert run(native, "check", HELLO, JIHOO_BACKEND="llvm") == b""
    # Program arguments have no effect on backend selection.
    assert run(native, "run", HELLO, "--", "--keep-ll") == EXPECTED
    for args in [("emit-llvm", HELLO), ("build", "--keep-ll", HELLO, "-o", work / "unused"),
                 ("emit-obj", "--target", "wasm32", HELLO, "-o", work / "unused")]:
        error = json.loads(run(native, *args, "--error-format=json", status=1))["diagnostics"][0]
        assert error["kind"] == "backend" and "jihoo-compat" in error["message"], error
        assert not (work / "unused").exists()

    shutil.copy(compiler.with_name("jihoo-compat"), compat)
    alias.symlink_to(compat.name)
    assert run(compat, "--version") == run(native, "--version") == run(alias, "--version")
    assert run(compat, "run", HELLO) == EXPECTED
    assert run(alias, "run", HELLO, JIHOO_BACKEND="tinyasm") == EXPECTED
    assert MISSING.encode() in run(alias, "run", HELLO, status=1)
    assert MISSING.encode() in run(native, "run", HELLO, JIHOO_BACKEND="llvm", status=1)
    failure = run(native, "run", HELLO, "--error-format=json", status=1,
                  JIHOO_BACKEND="clang", JIHOO_CC="/no-clang")
    assert "/no-clang" in json.loads(failure)["diagnostics"][0]["message"]
    assert run(native, "--compiler-executable", JIHOO_BACKEND="llvm").decode().strip() == str(compat)
    executable = work / "my program"
    run(native, "build", "--keep-ll", "-g", HELLO, "-o", executable)
    assert run(executable) == EXPECTED
    expected = run(compat, "emit-llvm", "-g", HELLO)
    assert b"!llvm.dbg.cu" in expected
    assert run(native, "emit-llvm", "-g", HELLO) == executable.with_suffix(".ll").read_bytes() == expected
    # Also support the old alias pointing at the native executable.
    alias.unlink()
    alias.symlink_to(native.name)
    assert MISSING.encode() in run(alias, "run", HELLO, status=1)
    # A mistaken installation of the native driver in both locations
    # must report an error after one hop instead of recursively forwarding.
    compat.unlink()
    compat.symlink_to(native.name)
    assert b"unknown command" in run(native, "emit-llvm", HELLO, status=2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "out/jihoo")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="jihoo-compat-") as work:
        check(args.compiler.resolve(), Path(work).resolve())
    print("Standalone and optional compiler driver checks passed")
