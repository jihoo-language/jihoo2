#!/usr/bin/env python3
"""Compare live compiler requests, cold CLI runs and file batches."""

import argparse
import json
import os
from pathlib import Path
import select
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "out/jihoo")
    compiler = parser.parse_args().compiler.resolve()
    os.chdir(ROOT)
    env = dict(os.environ, JIHOO_PATH=str(ROOT / "lib"), JIHOO_THREADS="1",
               JIHOO_BACKEND="tinyasm", JIHOO_LLVM="/no-llvm")
    for key in ("JIHOO_NO_ELAB", "JIHOO_CACHE_DIR", "JIHOO_CC", "JIHOO_LD"):
        env.pop(key, None)

    def cli(*args):
        return subprocess.run([compiler, *args], env=env, capture_output=True, timeout=60)

    with tempfile.TemporaryDirectory(prefix="jihoo-service-") as directory:
        root = Path(directory)
        source = root / "a space.jh"
        lib = root / "lib"
        lib.mkdir()
        helper = lib / "helper.jh"
        helper.write_text("pub fn answer() -> i64 { 42 }\n")
        source.write_text("import helper\nfn main() { println(helper.answer()) }\n")
        args = ["-I", str(lib), str(source)]
        output = root / "a.out"
        with subprocess.Popen([compiler, "daemon"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, env=env) as child:
            def ask(*words):
                child.stdin.write(json.dumps(words).encode() + b"\n")
                child.stdin.flush()
                assert select.select([child.stdout], [], [], 30)[0], words
                return json.loads(child.stdout.readline())

            def compare(*words):
                expected = cli(*words)
                result = ask(*words)
                assert (result["status"], result["stdout"].encode(), result["stderr"].encode()) == (
                    expected.returncode, expected.stdout, expected.stderr), (words, expected, result)
                return result

            try:
                assert ask("unknown", str(source))["status"] == 2
                assert ask("build", str(source))["status"] == 2
                assert ask("check", "a\0b.jh")["status"] == 2
                assert compare("check", *args)["reused"] == 0
                repeat = compare("check", *args)
                assert repeat["mir_hit"] and repeat["reused"] > 2, repeat
                assert compare("emit-mir", *args)["mir_hit"]
                built = ask("build", *args, "-o", str(output))
                assert built["status"] == 0 and built["mir_hit"], built
                assert subprocess.check_output([output]) == b"42\n"

                # Same length and mtime, then shadowing, removal and recovery.
                previous = helper.stat()
                helper.write_text("pub fn answer() -> i64 { 43 }\n")
                os.utime(helper, ns=(previous.st_atime_ns, previous.st_mtime_ns))
                changed = compare("check", *args)
                assert not changed["mir_hit"] and changed["reused"] == repeat["reused"] - 1
                shadow = root / "helper.jh"
                shadow.write_text("pub fn answer() -> bool { false }\n")
                assert not compare("check", *args)["mir_hit"]
                assert ask("build", *args, "-o", str(output))["status"] == 0
                assert subprocess.check_output([output]) == b"false\n"
                shadow.unlink()
                assert ask("build", *args, "-o", str(output))["status"] == 0
                assert subprocess.check_output([output]) == b"43\n"
                helper.unlink()
                assert compare("check", *args)["status"] == 1
                helper.write_text("pub fn answer( {\n")
                assert compare("check", *args, "--error-format=json")["status"] == 1
                helper.write_text("pub fn answer() -> i64 { 44 }\n")
                assert compare("check", *args)["status"] == 0
                assert not compare("check", *args, "--release")["mir_hit"]
                assert not compare("check", *args, "--lib")["mir_hit"]
                for case in ("tests/fail/borrow_mut_twice.jh", "tests/fail/use_after_move.jh",
                             str(root / "missing.jh")):
                    assert compare("check", case)["status"] == 1
                    assert compare("check", case, "--error-format=json")["status"] == 1
                broken = ["check", "tests/fail/borrow_mut_twice.jh"]
                assert not compare(*broken)["diagnostic_hit"]
                repeated_error = compare(*broken, "--error-format=json")
                assert repeated_error["diagnostic_hit"] and not repeated_error["mir_hit"]
                assert not compare(*broken, "--target", "aarch64", "--lib")["diagnostic_hit"]
                helper.write_text("pub fn answer() -> i64 { true }\n")
                assert compare("check", *args)["status"] == 1
                assert compare("check", *args, "--error-format=json")["diagnostic_hit"]
                before = helper.stat()
                helper.write_text("pub fn answer() -> i64 { 4444 }\n")
                os.utime(helper, ns=(before.st_atime_ns, before.st_mtime_ns))
                recovered = compare("check", *args)
                assert recovered["status"] == 0 and not recovered["diagnostic_hit"]
                for mode in ("text", "json"):
                    failed = compare("emit-obj", *args, "-o", str(root / "missing" / "object.o"),
                                     "--error-format=" + mode)
                    assert failed["status"] == 1 and "cannot write" in failed["stderr"]
                for target in ("x86_64", "aarch64"):
                    for path in ("examples/hello.jh", "examples/freestanding.jh"):
                        flags = ["emit-obj", "--target", target, path, "-o", str(output)]
                        assert cli(*flags).returncode == 0
                        expected = output.read_bytes()
                        output.unlink()
                        result = ask(*flags)
                        assert result["status"] == 0 and output.read_bytes() == expected, (flags, result)
            finally:
                child.stdin.close()
                try:
                    child.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    child.kill()
                    raise
            assert child.returncode == 0 and not child.stderr.read()

        requests = root / "requests.jsonl"
        requests.write_text('bad json\n["check","examples/hello.jh"]\n["check","examples/hello.jh"]')
        batch = cli("daemon", requests)
        assert batch.returncode == 0 and not batch.stderr, batch
        rows = list(map(json.loads, batch.stdout.splitlines()))
        assert [row["status"] for row in rows] == [2, 0, 0]
        assert rows[2]["mir_hit"]
        deps = cli("deps", "--inputs-batch", "--", "tests/run/basics.jh", "tests/fail/use_after_move.jh")
        assert deps.returncode == 0
        for path, row in zip(["tests/run/basics.jh", "tests/fail/use_after_move.jh"],
                             deps.stdout.splitlines(), strict=True):
            assert set(map(Path.resolve, map(Path, json.loads(row)))) == set(
                map(Path, cli("deps", path).stdout.decode().splitlines()))
    print("Compiler service: snapshots, invalidation, recovery, diagnostics and objects passed")


if __name__ == "__main__":
    main()
