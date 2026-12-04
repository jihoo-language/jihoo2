"""Smoke-test exact cases with a compiled runner and a fake compiler."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main(runner):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)

        def write(path, text):
            dest = root / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(text)
            return dest

        write("compiler/main.jh", "")
        write("tests/runner.jh", "")
        write("tests/incremental.jh", "")
        write("tests/run/a.jh", "//> ran\n// args: arg\n// exit: 7\n// run-release\n")
        write("tests/fail/b.jh", "// error: oops\n// no-error: unexpected\n")
        write("tests/verify/c.jh", "//> unproved\n")
        write("tests/test/d.jh", "//> tested\n")
        write("lib/std/e.jh", "#[test]\n")
        write("lib/std/no_test.jh", "// #[test]\n")
        write("examples/f.jh", "")
        (root / "tests/run/a-link.jh").symlink_to("a.jh")
        (root / "tests/run/dir.jh").mkdir()
        compiler = write("fake-jihoo", f"#!{sys.executable}\n" + r'''
import json, os, sys
from pathlib import Path
cmd, *args = sys.argv[1:]
with open("calls", "a") as log:
    print(json.dumps([cmd, *args]), file=log)
if cmd == "--compiler-executable":
    print(sys.argv[0])
elif cmd == "deps":
    for p in args[args.index("--") + 1:]:
        print(json.dumps({"schema": 1, "path": p}, separators=(",", ":")))
elif cmd in ("emit-mir", "check") and args == ["tests/fail/b.jh"]:
    assert cmd != "check" or os.environ["JIHOO_NO_ELAB"] == "1"
    sys.exit("oops")
elif cmd == "verify" and args == ["--all", "tests/verify/c.jh"]:
    print("tests/verify/c.jh:unproved")
    sys.exit(1)
elif cmd == "test" and args == ["-O1", "tests/test/d.jh"]:
    print("tested")
elif cmd == "test" and args == ["-O1", "lib/std/e.jh"]:
    print("running 1 test")
elif cmd == "build" and "tests/run/a.jh" in args:
    p = Path(args[args.index("-o") + 1])
    p.write_text('#!/bin/sh\n[ "$1" = arg ] || exit 2\necho ran\nexit 7\n')
    p.chmod(0o700)
elif cmd == "build" and "examples/f.jh" in args:
    p = Path(args[args.index("-o") + 1])
    p.write_text('#!/bin/sh\nexit 42\n')
    p.chmod(0o700)
else:
    sys.exit(f"unexpected compiler action: {cmd} {args}")
''')
        compiler.chmod(0o700)
        env = os.environ | {"JIHOO_COMPILER": str(compiler), "JIHOO_TEST_CACHE": "0",
                            "JIHOO_TEST": "unrelated", "JIHOO_TEST_OPT": "-O0",
                            "JIHOO_BACKEND": "stub"}

        def run(*args, status=0, message=None):
            result = subprocess.run([runner, *args], cwd=root, env=env, capture_output=True,
                                    text=True, timeout=10)
            assert result.returncode == status, result
            assert message is None or message in result.stdout + result.stderr, result

        for args in [(), ("run",), ("tests/run/missing.jh",), ("./tests/run/a.jh",),
                     ("tests/run/a-link.jh",), ("tests/run/dir.jh",), ("lib/std/no_test.jh",),
                     ("tests/run/a.jh", "check"), ("tests/run/a.jh", "tests/run/missing.jh")]:
            run("--cache", "--case", *args, status=2)
        run("run", "--case", "tests/run/a.jh", status=2)
        log = root / "calls"
        assert not log.exists()

        run("--cache", "--case", "tests/run/a.jh", "tests/run/a.jh", "tests/fail/b.jh",
            "tests/verify/c.jh", "tests/test/d.jh", "lib/std/e.jh", message="5 tests passed")
        calls = [json.loads(line) for line in log.read_text().splitlines()]
        builds = [args for cmd, *args in calls if cmd == "build"]
        assert len(builds) == 2 and "--release" in builds[1], calls
        ordinary = [args for cmd, *args in calls if cmd == "deps" and "--tests" not in args]
        assert len(ordinary) == 1 and ordinary[0][-2:] == ["tests/fail/b.jh", "tests/verify/c.jh"]
        run("--case", "examples/f.jh", status=1, message="exited with 42")


if __name__ == "__main__":
    main(str(Path(sys.argv[1]).resolve(strict=True)))
