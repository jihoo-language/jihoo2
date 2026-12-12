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
COMPAT = os.environ.get("JIHOO_COMPAT") == "1"


def call(compiler, *args, cwd=ROOT, **settings):
    env = dict(os.environ)
    for var in ["JIHOO_CACHE_DIR", "JIHOO_BACKEND", "JIHOO_TEST_CACHE", "JIHOO_TEST"]:
        env.pop(var, None)
    env["JIHOO_BACKEND"] = "llvm" if COMPAT else "tinyasm"
    env.update({k: str(v) for k, v in settings.items()})
    env.setdefault("JIHOO_PATH", str(ROOT / "lib"))
    return subprocess.run([str(compiler), *map(str, args)], env=env, cwd=cwd,
                          capture_output=True, timeout=120)


def okay(result):
    assert result.returncode == 0, (result.args, result.stdout, result.stderr)
    return result


def object_outputs(compiler, tmp):
    main = tmp / "main.jh"
    main.write_text("fn f(x: i64) -> i64 { x +% 2 }\nfn main() { println(f(7)) }\n")
    for target in ["x86_64", "aarch64"]:
        command = "emit-llvm" if COMPAT else "emit-mir"
        expected_ir = okay(call(compiler, command, main, "--target", target)).stdout
        objects = []
        for threads in ["1", "2", "default"]:
            env = {} if threads == "default" else {"JIHOO_THREADS": threads}
            ir = okay(call(compiler, command, main, "--target", target, **env))
            assert ir.stdout == expected_ir
            out = tmp / f"{target}-{threads}.o"
            okay(call(compiler, "emit-obj", main, "--target", target, "-o", out, **env))
            objects.append(out.read_bytes())
        assert objects[0] == objects[1] == objects[2]

        if not COMPAT:
            continue
        cache = tmp / f"objects-{target}"
        out = tmp / "output.o"
        flags = ("emit-obj", main, "--target", target, "-o", out, "--time-passes")

        def emit(*extra, hit=False, mode=None):
            result = okay(call(compiler, *flags, *extra, JIHOO_CACHE_DIR=cache))
            names, _ = phases(result.stderr.decode())
            assert ("LLVM cache" in names) == hit, names
            assert ("LLVM parse" in names) != hit, names
            assert out.read_bytes() == objects[0]
            if mode is not None:
                assert out.stat().st_mode & 0o777 == mode
            out.unlink()

        emit("--no-cache")
        assert not cache.exists()
        emit()
        entry, = (cache / "objects").iterdir()
        original = entry.read_bytes()
        emit(hit=True)
        # Restoring over an ordinary file keeps its permissions.
        out.write_bytes(b"old")
        out.chmod(0o640)
        emit(hit=True, mode=0o640)
        emit("--no-cache")
        clang = okay(call(compiler, *flags, JIHOO_CACHE_DIR=cache, JIHOO_BACKEND="clang"))
        assert "LLVM parse" in phases(clang.stderr.decode())[0]
        assert out.read_bytes() == objects[0]
        out.unlink()
        entry.write_bytes(original[:70])
        emit()
        assert entry.read_bytes() == original

    if not COMPAT:
        return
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


def tinyasm_objects(compiler, tmp):
    source = tmp / "importer.jh"
    source.write_text("import sample\nfn main() { println(sample.number()) }\n")
    library = tmp / "lib"
    library.mkdir()
    dependency = library / "sample.jh"
    dependency.write_text("pub fn number() -> i64 { 7 }\n")
    root = tmp / "tinyasm-cache"
    output = tmp / "native.o"
    settings = dict(JIHOO_CACHE_DIR=root, JIHOO_BACKEND="tinyasm")

    def compile_job(*args, hit=False, disabled=False):
        result = okay(call(compiler, *args, "--time-passes", "-I", library, **settings))
        names, rest = phases(result.stderr.decode())
        assert rest == "" and ("tinyasm cache" in names) == hit, result.stderr
        assert ("sema" in names) != hit and ("tinyasm object" in names) != hit, names
        assert ("object store" in names) == (not hit and not disabled), names
        if args[0] in ("build", "run", "test"):
            assert "link" in names, names
        return result.stdout

    flags = ("emit-obj", source, "-o", output)
    compile_job(*flags, "--no-cache", disabled=True)
    original = output.read_bytes()
    assert not root.exists()
    compile_job(*flags)
    entry, = (root / "tinyasm").iterdir()
    payload = entry.read_bytes()
    assert payload[32:] == original
    output.write_bytes(b"old")
    output.chmod(0o640)
    compile_job(*flags, hit=True)
    assert output.read_bytes() == original and output.stat().st_mode & 0o777 == 0o640
    entry.write_bytes(payload[:-1])
    compile_job(*flags, "--no-cache", disabled=True)
    assert entry.read_bytes() == payload[:-1]
    compile_job(*flags)
    assert entry.read_bytes() == payload
    compile_job(*flags, "-g", disabled=True)
    report = tmp / "report.json"
    compile_job(*flags, "--comptime-report", report, disabled=True)
    assert json.loads(report.read_text())
    for option in ("--release", "-O0", "-mno-red-zone", "--lib", "--freestanding",
                   "--sanitize=address", "--sanitize=thread"):
        compile_job(*flags, option)
        emitted = output.read_bytes()
        compile_job(*flags, option, hit=True)
        assert output.read_bytes() == emitted
    for target in ("x86_64", "aarch64"):
        compile_job(*flags, "--target", target, hit=target == os.uname().machine)
        saved = output.read_bytes()
        compile_job(*flags, "--target", target, hit=True)
        assert saved == output.read_bytes()
    assert compile_job("run", source, hit=True) == b"7\n"
    # Even with a cached freestanding object, a bad link combination must fail.
    rejected = call(compiler, "build", source, "-I", library, "--freestanding", "-pie",
                    "-o", tmp / "invalid", **settings)
    assert rejected.returncode and b"-pie requires" in rejected.stderr, rejected

    # Resolve the current graph on each hit. An edit preserving mtime
    # or a new nearer import must invalidate the previous object.
    previous = dependency.stat()
    dependency.write_text("pub fn number() -> i64 { 8 }\n")
    os.utime(dependency, ns=(previous.st_atime_ns, previous.st_mtime_ns))
    assert compile_job("run", source) == b"8\n"
    closer = tmp / "sample.jh"
    closer.write_text("pub fn number() -> i64 { 9 }\n")
    assert compile_job("run", source) == b"9\n"
    closer.write_text("pub fn number() -> i64 { true }\n")
    bad = call(compiler, "run", source, "-I", library, **settings)
    assert bad.returncode == 1 and not bad.stdout and bad.stderr, bad
    closer.unlink()
    assert compile_job("run", source, hit=True) == b"8\n"

    # The test harness participates in the key. Filters only affect execution.
    harness = tmp / "unit.jh"
    harness.write_text("fn main() {}\n#[test]\nfn one() {}\n#[test]\nfn two() {}\n")
    compile_job("emit-obj", harness, "-o", output)
    assert b"2 passed" in compile_job("test", harness)
    filtered = okay(call(compiler, "test", harness, "--time-passes", "--", "one", **settings))
    assert b"1 filtered out" in filtered.stdout and b"tinyasm cache" in filtered.stderr

    # Linked inputs must be consulted even with an unchanged Jihoo object.
    source.write_text("extern fn value() -> i64\nfn main() { println(unsafe { value() }) }\n")
    linked = tmp / "value.c"
    linked.write_text("long value(void) { return 1; }\n")
    assert compile_job("run", source, linked) == b"1\n"
    linked.write_text("long value(void) { return 2; }\n")
    assert compile_job("run", source, linked, hit=True) == b"2\n"


def executable_output(compiler, tmp):
    # The built-in linker and cache share the same atomic output code.
    # Refuse aliases so a successful rename cannot break another name.
    out = tmp / "program"
    alias = tmp / "another-name"

    def build():
        return call(compiler, "build", "examples/freestanding.jh", "-o", out,
                    JIHOO_BACKEND="tinyasm", JIHOO_LINKER="tinyasm")

    okay(build())
    assert os.access(out, os.X_OK)
    image = out.read_bytes()
    out.replace(alias)
    alias.write_bytes(b"original")
    out.symlink_to(alias.name)
    assert build().returncode == 1
    assert out.is_symlink() and alias.read_bytes() == b"original"
    out.unlink()
    os.link(alias, out)
    assert build().returncode == 1
    assert out.samefile(alias) and alias.read_bytes() == b"original"
    alias.unlink()
    okay(build())
    assert out.read_bytes() == image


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
    (fixture / "lib/jihoo").mkdir(parents=True)
    for name in ["tests/runner.jh", "tests/incremental.jh", "tests/batch.jh", "lib/jihoo/json.jh"]:
        shutil.copyfile(ROOT / name, fixture / name)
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
    def objects(directory):
        entries = directory / ("objects" if COMPAT else "tinyasm")
        return {p.name: p.stat().st_mtime_ns for p in entries.iterdir()}

    saved_objects = objects(default)
    assert saved_objects
    assert not (default / "proofs").exists()
    assert b"1 input hits, 0 IR hits" in okay(trial(JIHOO_TEST_CACHE="1")).stdout
    if not COMPAT and not any(os.environ.get(k) for k in ("JIHOO_CC", "JIHOO_LD", "JIHOO_LINKER")):
        # Ordinary tinyasm cases still cache passes on a minimal installation.
        utilities = tmp / "utilities"
        utilities.mkdir()
        for name in ("env", "mkdir", "mktemp", "pwd", "realpath", "rm", "sha256sum", "stat"):
            (utilities / name).symlink_to(shutil.which(name))
        assert b"0 input hits" in okay(trial("--cache", PATH=utilities)).stdout
        assert b"1 input hits" in okay(trial("--cache", PATH=utilities)).stdout
    # A changed selection forces a runner miss for the same build. The
    # compiler should reuse the cached objects without rewriting them.
    assert b"0 input hits, 0 IR hits" in okay(trial("--cache", JIHOO_TEST="cached")).stdout
    assert objects(default) == saved_objects
    explicit = tmp / "explicit-compiler-cache"
    assert b"0 input hits, 0 IR hits" in okay(
        trial("--cache", JIHOO_CACHE_DIR=explicit, JIHOO_TEST="case")
    ).stdout
    assert objects(explicit)
    before = copy.stat()
    with copy.open("ab") as output:
        output.write(b"changed compiler identity")
    os.utime(copy, ns=(before.st_atime_ns, before.st_mtime_ns))
    # A compiler identity change invalidates native results. Only the
    # compatibility backend can recognize identical generated LLVM IR.
    expected = b"0 input hits, 2 IR hits" if COMPAT else b"0 input hits, 0 IR hits"
    assert expected in okay(trial("--cache")).stdout
    if not COMPAT:
        assert objects(default).keys() > saved_objects.keys()
    dep.write_text("pub fn number() -> i64 { 8 }\n")
    changed = trial("--cache")
    assert changed.returncode == 1 and b"got (exit 0):\n8" in changed.stderr, changed
    assert b"0 input hits, 0 IR hits" in changed.stdout
    updated_objects = objects(default)
    assert updated_objects.keys() > saved_objects.keys()
    assert all(updated_objects.get(k) == v for k, v in saved_objects.items())
    dep.write_text("pub fn number() -> i64 { 7 }\n")
    case.write_text("//> 7\nimport value.dep\nimport std.env\nfn main() {\n"
                    "    let _ = env.get(\"UNTRACKED\")\n    println(dep.number())\n}\n")
    for _ in range(2):
        assert b"0 input hits, 0 IR hits" in okay(trial("--cache")).stdout

    # A new local header can affect a linked case without changing the
    # Jihoo manifest, the C file or the header's size and mtime.
    ffi = fixture / "tests/ffi"
    ffi.mkdir()
    (ffi / "native.c").write_text('#include "value.h"\nlong value(void) { return VALUE; }\n')
    header = ffi / "value.h"
    header.write_text("#define VALUE 7\n")
    case.write_text("//> 7\n// link: tests/ffi/native.c\nextern fn value() -> i64\n"
                    "fn main() { println(unsafe { value() }) }\n")
    assert b"0 input hits" in okay(trial("--cache")).stdout
    assert b"1 input hits" in okay(trial("--cache")).stdout
    previous = header.stat()
    header.write_text("#define VALUE 8\n")
    os.utime(header, ns=(previous.st_atime_ns, previous.st_mtime_ns))
    changed = trial("--cache")
    assert changed.returncode == 1 and b"got (exit 0):\n8" in changed.stderr, changed
    (fixture / "external.c").write_text("long value(void) { return 7; }\n")
    case.write_text(case.read_text().replace("tests/ffi/native.c", "external.c"))
    for _ in range(2):
        assert b"0 input hits" in okay(trial("--cache")).stdout


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "out/jihoo")
    compiler = parser.parse_args().compiler.resolve()
    with tempfile.TemporaryDirectory(prefix="jihoo-cache-") as temp:
        tmp = Path(temp)
        executable_output(compiler, tmp)
        dependencies(compiler, tmp)
        if COMPAT and "/" not in os.environ.get("JIHOO_LLVM", ""):
            raise SystemExit("LLVM object cache checks need JIHOO_LLVM set to a library path")
        object_outputs(compiler, tmp)
        if not COMPAT:
            tinyasm_objects(compiler, tmp)
        runner(compiler, tmp)


if __name__ == "__main__":
    main()
