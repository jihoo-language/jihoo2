#!/usr/bin/env python3
"""Compare cache modes, corrupt entries, dependency resolution and runner cutoffs."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

from time_passes import phases

ROOT = Path(__file__).resolve().parents[1]


def call(compiler, *args, cwd=ROOT, **settings):
    env = dict(os.environ)
    for var in ["JIHOO_CACHE_DIR", "JIHOO_BACKEND", "JIHOO_TEST_CACHE", "JIHOO_TEST"]:
        env.pop(var, None)
    env.update({k: str(v) for k, v in settings.items()})
    env.setdefault("JIHOO_PATH", str(ROOT / "lib"))
    return subprocess.run([str(compiler), *map(str, args)], env=env, cwd=cwd,
                          capture_output=True, timeout=120)


def okay(result):
    assert result.returncode == 0, (result.args, result.stdout, result.stderr)
    return result


def object_cache(compiler, tmp):
    main = tmp / "main.jh"
    main.write_text("fn f(x: i64) -> i64 { x +% 2 }\nfn main() { println(f(7)) }\n")
    for target in ["x86_64", "aarch64"]:
        expected_ir = okay(call(compiler, "emit-llvm", main, "--target", target)).stdout
        objects = []
        for threads in ["1", "2", "default"]:
            env = {} if threads == "default" else {"JIHOO_THREADS": threads}
            ir = okay(call(compiler, "emit-llvm", main, "--target", target, **env))
            assert ir.stdout == expected_ir
            out = tmp / f"{target}-{threads}.o"
            okay(call(compiler, "emit-obj", main, "--target", target, "-o", out, **env))
            objects.append(out.read_bytes())
        assert objects[0] == objects[1] == objects[2]

        cache = tmp / f"objects-{target}"
        out = tmp / "output.o"
        flags = ("emit-obj", main, "--target", target, "-o", out, "--time-passes")

        def emit(*extra, hit=False):
            result = okay(call(compiler, *flags, *extra, JIHOO_CACHE_DIR=cache))
            names, _ = phases(result.stderr.decode())
            assert ("LLVM cache" in names) == hit, names
            assert ("LLVM parse" in names) != hit, names
            assert out.read_bytes() == objects[0]
            out.unlink()

        emit("--no-cache")
        assert not cache.exists()
        emit()
        entry, = (cache / "objects").iterdir()
        original = entry.read_bytes()
        emit(hit=True)
        emit("--no-cache")
        clang = okay(call(compiler, *flags, JIHOO_CACHE_DIR=cache, JIHOO_BACKEND="clang"))
        assert "LLVM parse" in phases(clang.stderr.decode())[0]
        assert out.read_bytes() == objects[0]
        out.unlink()
        entry.write_bytes(original[:70])
        emit()
        assert entry.read_bytes() == original

    # Compare the entire stored split set as well as the linked executable.
    payloads, executables = [], []
    for threads in ["1", "2", "default"]:
        cache = tmp / f"split-{threads}"
        out = tmp / "exe"
        env = {} if threads == "default" else {"JIHOO_THREADS": threads}
        args = ("build", main, "-o", out, "--keep-ll", "--time-passes")
        settings = dict(JIHOO_CACHE_DIR=cache, JIHOO_CODEGEN_UNITS="3", **env)
        okay(call(compiler, *args, **settings))
        entry, = (cache / "objects").iterdir()
        cold = entry.read_bytes()
        assert struct.unpack_from("<q", cold, 32)[0] == 3
        exe = out.read_bytes()
        out.with_suffix(".ll").unlink()
        warm = okay(call(compiler, *args, **settings))
        assert "LLVM cache" in phases(warm.stderr.decode())[0]
        assert out.with_suffix(".ll").exists() and exe == out.read_bytes()
        okay(call(compiler, *args, "--no-cache", **settings))
        assert exe == out.read_bytes()
        entry.write_bytes(b"corrupt")
        rebuilt = okay(call(compiler, *args, **settings))
        assert "LLVM parse" in phases(rebuilt.stderr.decode())[0]
        assert exe == out.read_bytes() and entry.read_bytes() == cold
        payloads.append(cold)
        executables.append(exe)
    assert payloads[0] == payloads[1] == payloads[2]
    assert executables[0] == executables[1] == executables[2]


def compare(result, want):
    assert (result.returncode, result.stdout, result.stderr) == (
        want.returncode, want.stdout, want.stderr), result.args


def frame(data):
    return struct.pack("<Q", len(data)) + data


def kernel_invalid(entry):
    payload = entry.read_bytes()[32:]
    rows, = struct.unpack_from("<q", payload)
    at = 8
    for _ in range(rows):
        size, = struct.unpack_from("<q", payload, at)
        at += 8 + 8 * size
    if len(payload) <= at + 17 or payload[at] != 1:
        return None
    cuts, weights = struct.unpack_from("<qq", payload, at + 1)
    if cuts or weights <= 0:
        return None
    # Zero weighted sum passes the decoder but is rejected by the kernel.
    bad = payload[:at + 9] + b"\0" * 8 + payload[at + 17 + 24 * weights:]
    checksum = hashlib.sha256(frame(b"jihoo cache entry v1")
                              + frame(entry.name.encode()) + frame(bad)).digest()
    return checksum + bad


def certificate_cache(compiler, tmp):
    for i, flags in enumerate([(), ("--release",), ("--audit-proved",)]):
        cache = tmp / f"proofs-{i}"
        source = ROOT / "tests/verify/slices.jh"
        args = ("emit-llvm", source, *flags)
        baseline = okay(call(compiler, *args))
        compare(call(compiler, *args, JIHOO_CACHE_DIR=cache), baseline)
        entries = sorted((cache / "proofs").iterdir())
        before = [p.stat().st_mtime_ns for p in entries]
        assert entries
        compare(call(compiler, *args, JIHOO_CACHE_DIR=cache), baseline)
        assert before == [p.stat().st_mtime_ns for p in entries]
        compare(call(compiler, *args, "--no-cache", JIHOO_CACHE_DIR=cache), baseline)
        entry, malformed = next((p, bad) for p in entries if (bad := kernel_invalid(p)))
        original = entry.read_bytes()
        entry.write_bytes(malformed)
        compare(call(compiler, *args, JIHOO_CACHE_DIR=cache), baseline)
        assert entry.read_bytes() == original
        entry.write_bytes(original[:20])
        compare(call(compiler, *args, JIHOO_CACHE_DIR=cache), baseline)
        assert entry.read_bytes() == original

        verify_flags = tuple(f for f in flags if f != "--audit-proved")
        bad = tmp / "bad-contract.jh"
        bad.write_text("fn f(x: i64) -> i64\n    ensures result == 0\n{ x }\n"
                       "fn main() { println(f(1)) }\n")
        for source in [ROOT / "tests/verify/slices.jh", bad]:
            for cmd, opts in [("verify", ("--all",)), ("emit-llvm", ("--error-format=json",))]:
                verify = (cmd, *opts, source, *verify_flags)
                want = call(compiler, *verify)
                compare(call(compiler, *verify, JIHOO_CACHE_DIR=cache), want)
                compare(call(compiler, *verify, JIHOO_CACHE_DIR=cache), want)
                compare(call(compiler, *verify, "--no-cache", JIHOO_CACHE_DIR=cache), want)


def dependencies(compiler, tmp):
    source = tmp / "deps.jh"
    source.write_text("import mylib\nfn main() { println(mylib.number()) }\n")
    inc = tmp / "include"
    inc.mkdir()
    for variant in ["mylib.jh", "mylib.aarch64.jh", "mylib.aarch64.freestanding.jh"]:
        (inc / variant).write_text("pub fn number() -> i64 { 7 }\n")

    def manifest(*args):
        out = okay(call(compiler, "deps", source, "--manifest", "-I", inc, *args))
        return json.loads(out.stdout)

    native = manifest("--target", "aarch64", "--lib")
    files = {Path(f["path"]).name: f for f in native["files"]}
    assert "mylib.aarch64.jh" in files and "mylib.jh" not in files
    h = hashlib.sha256((inc / "mylib.aarch64.jh").read_bytes()).hexdigest()
    assert files["mylib.aarch64.jh"]["sha256"] == h
    graph = native["modules"]
    edge, = graph[native["root"]]["imports"]
    assert edge["alias"] == "mylib" and graph[edge["module"]]["real"] == str(inc / "mylib.aarch64.jh")
    assert native == manifest("--target", "aarch64")
    # An explicit target: the default is the host's, and on aarch64 that
    # picks mylib.aarch64.jh.
    lines = okay(call(compiler, "deps", "--target", "x86_64", "-I", inc, source)).stdout.decode().splitlines()
    assert lines == sorted(set(lines)) and str(source) in lines and str(inc / "mylib.jh") in lines
    assert str(ROOT / "lib/std/env.jh") not in lines
    tests = manifest("--tests")
    assert any(m["real"] == str(ROOT / "lib/std/env.jh") for m in tests["modules"])
    assert all(f["path"] != "<tests>" for f in tests["files"])
    source.write_text("#![freestanding]\n" + source.read_text())
    freestanding = manifest("--target", "aarch64")
    assert freestanding["profile"] == "freestanding"
    assert any(m["real"] == str(inc / "mylib.aarch64.freestanding.jh") for m in freestanding["modules"])

    native_root = tmp / 'mixed"root.jh'
    native_root.write_text("import mylib as m\n#[test]\nfn test_import() { assert(m.number() == 7, \"ok\") }\n")
    (inc / "mylib.aarch64.jh").write_text("pub fn number() -> i64 { 7 }\n#[test]\nfn test_number() {}\n")
    alias = tmp / "alias.jh"
    alias.symlink_to(native_root)
    malformed = tmp / "malformed.jh"
    malformed.write_text("fn main(\n")
    unresolved = tmp / "unresolved.jh"
    unresolved.write_text("import no_such_module\nfn main() {}\n")
    absent = tmp / "absent.jh"
    paths = [source, native_root, malformed, alias, unresolved, absent, native_root]
    for flags in [(), ("--tests",), ("--lib", "--no-prelude")]:
        options = ("--target", "aarch64", "-I", inc, *flags)
        out = okay(call(compiler, "deps", "--manifest-batch", *options, "--", *paths))
        lines = out.stdout.splitlines(keepends=True)
        assert not out.stderr and len(lines) == len(paths)
        for path, line in zip(paths, lines):
            single = call(compiler, "deps", "--manifest", *options, path)
            if path in [malformed, unresolved, absent]:
                row = json.loads(line)
                assert single.returncode != 0 and row["path"] == str(path) and row["error"]
                assert not single.stdout and row["error"].encode() in single.stderr
            else:
                assert okay(single).stdout == line, (path, flags)

    # Recheck a higher-priority target variant on the next invocation.
    override = tmp / "mylib.aarch64.jh"
    override.write_text("pub fn number() -> i64 { 8 }\n")
    out = okay(call(compiler, "deps", "--manifest-batch", "--target", "aarch64", "-I", inc, native_root))
    assert any(m["real"] == str(override) for m in json.loads(out.stdout)["modules"])


def runner(compiler, tmp):
    executable = tmp / "runner"
    okay(call(compiler, "build", "-O1", ROOT / "tests/runner.jh", "-o", executable))
    okay(call(sys.executable, ROOT / "tests/dev_cases.py", executable))
    fixture = tmp / "checkout"
    (fixture / "tests/run").mkdir(parents=True)
    (fixture / "compiler").mkdir()
    (fixture / "compiler/main.jh").write_text("fn main() {}\n")
    for name in ["runner.jh", "incremental.jh"]:
        shutil.copyfile(ROOT / "tests" / name, fixture / "tests" / name)
    case = fixture / "tests/run/cached_case.jh"
    dep = fixture / "tests/run/value/dep.jh"
    dep.parent.mkdir()
    dep.write_text("pub fn number() -> i64 { 7 }\n")
    case.write_text("//> 7\n// run-release\nimport value.dep\nfn main() { println(dep.number()) }\n")
    (fixture / "tests/cache-pure.txt").write_text("tests/run/cached_case.jh\n")
    copy = tmp / "compiler-copy"
    # Use the real binary for wrapped toolchains.
    reported = okay(call(compiler, "--compiler-executable")).stdout.decode().strip()
    shutil.copy2(reported, copy)
    # A compiler from the Nix store is read-only, and copy2 keeps its mode.
    copy.chmod(0o755)

    def trial(*args, **settings):
        settings.setdefault("JIHOO_TEST", "cached_case")
        return call(executable, *args, "run", cwd=fixture, JIHOO_COMPILER=copy, **settings)

    inherited = tmp / "unexpected-compiler-cache"
    baseline = okay(trial(JIHOO_CACHE_DIR=inherited))
    assert b"cache:" not in baseline.stdout and not inherited.exists()
    assert b"0 input hits, 0 IR hits" in okay(trial("--cache")).stdout
    default = fixture / "out/.jihoo-cache"
    def entries(directory, kind):
        return {p.name: p.stat().st_mtime_ns for p in (directory / kind).iterdir()}

    saved_objects = entries(default, "objects")
    saved_proofs = entries(default, "proofs")
    assert saved_objects and saved_proofs
    assert b"1 input hits, 0 IR hits" in okay(trial(JIHOO_TEST_CACHE="1")).stdout
    # A changed selection forces a runner miss for the same build. The
    # compiler should use both caches without rewriting entries.
    assert b"0 input hits, 0 IR hits" in okay(trial("--cache", JIHOO_TEST="cached")).stdout
    assert entries(default, "objects") == saved_objects
    assert entries(default, "proofs") == saved_proofs
    explicit = tmp / "explicit-compiler-cache"
    assert b"0 input hits, 0 IR hits" in okay(
        trial("--cache", JIHOO_CACHE_DIR=explicit, JIHOO_TEST="case")
    ).stdout
    assert entries(explicit, "objects") and entries(explicit, "proofs")
    with copy.open("ab") as output:
        output.write(b"changed compiler identity")
    assert b"0 input hits, 2 IR hits" in okay(trial("--cache")).stdout
    dep.write_text("pub fn number() -> i64 { 8 }\n")
    changed = trial("--cache")
    assert changed.returncode == 1 and b"got (exit 0):\n8" in changed.stderr, changed
    assert b"0 input hits, 0 IR hits" in changed.stdout
    assert entries(default, "objects").keys() > saved_objects.keys()
    assert all(entries(default, "objects").get(k) == v for k, v in saved_objects.items())
    dep.write_text("pub fn number() -> i64 { 7 }\n")
    case.write_text("//> 7\nimport value.dep\nimport std.env\nfn main() {\n"
                    "    let _ = env.get(\"UNTRACKED\")\n    println(dep.number())\n}\n")
    for _ in range(2):
        assert b"0 input hits, 0 IR hits" in okay(trial("--cache")).stdout


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "out/jihoo")
    compiler = parser.parse_args().compiler.resolve()
    with tempfile.TemporaryDirectory(prefix="jihoo-cache-") as temp:
        tmp = Path(temp)
        dependencies(compiler, tmp)
        certificate_cache(compiler, tmp)
        # LLVM caching deliberately requires an explicit shared-library path.
        # Toolchain tests set it on Nix and in the development environment.
        if "/" in os.environ.get("JIHOO_LLVM", ""):
            object_cache(compiler, tmp)
            runner(compiler, tmp)


if __name__ == "__main__":
    main()
