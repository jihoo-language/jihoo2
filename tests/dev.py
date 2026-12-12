#!/usr/bin/env python3
"""Offline smoke tests for scripts/dev.py; all compiler and test calls are fakes."""

import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time
import unittest


HELPER = Path(__file__).resolve().parents[1] / "scripts/dev.py"
CASE = "tests/run/a.jh"
OTHER = "tests/fail/space name.jh"
SEED = "seed/bin/jihoo"
FAKE = """\
#!/usr/bin/python3
import json, os, sys, time
from pathlib import Path

args = sys.argv[1:]
building = Path(sys.argv[0]).name == 'jihoo'
with open('calls', 'a') as f:
    print(json.dumps(['seed' if building else 'runner', args, dict(os.environ),
                      sorted(os.sched_getaffinity(0))]), file=f)
if building:
    assert args[0] == 'build' and args[-2] == '-o', args
    if Path('fail-build').exists():
        sys.exit(31)
    if Path('omit-output').exists():
        sys.exit(0)
    if Path('edit-during-build').exists():
        Path('compiler/main.jh').write_text('edit during build')
    dest = Path(args[-1])
    dest.write_bytes(Path(sys.argv[0]).read_bytes())
    dest.chmod(0o755)
else:
    assert args[:2] == ['--cache', '--case'] and len(args) > 2, args
    assert os.environ['JIHOO_COMPILER'] == 'out/dev-jihoo'
    if Path('hold').exists():
        time.sleep(0.4)
        with open('calls', 'a') as f:
            print(json.dumps(['done']), file=f)
    if Path('fail-run').exists():
        sys.exit(17)
"""


class DevTest(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (self.root / "scripts").mkdir()
        shutil.copyfile(HELPER, self.root / "scripts/dev.py")
        self.env = {
            **os.environ,
            "GRAFT_ENV": "1",
            "INPUT_JIHOO_SEED": str(self.root / "seed"),
            "JIHOO_CC": str(self.root / "tool/cc"),
            "JIHOO_LD": str(self.root / "tool/ld"),
            "JIHOO_LLVM": str(self.root / "tool/llvm"),
            "JIHOO_THREADS": "1",
            "JIHOO_TEST": "stale filter",
            "JIHOO_PATH": "/wrong/lib",
            "JIHOO_COMPILER": "out/jihoo",
            "JIHOO_CACHE_DIR": "out/wrong-cache",
            "JIHOO_TEST_CACHE": "1",
            "JIHOO_BACKEND": "ambient-backend",
            "JIHOO_TEST_OPT": "-O3",
            "JIHOO_NO_ELAB": "1",
            "GRAFT_HOST_SOCK": "/unused/one",
        }
        self.env.pop("JIHOO_DEV_SEED", None)
        for path in (
            "bootstrap/seed-cc", "bootstrap/seed-driver", "graft.graft", "graft.lock",
            "bootstrap/VERSION", "bootstrap/SHA256SUMS",
            f"bootstrap/jihoo-{platform.machine()}-linux.tar.gz", "compiler/main.jh",
            "lib/std/prelude.jh", "tests/runner.jh", "tests/incremental.jh", CASE, OTHER,
            "seed/share/jihoo/lib/std/prelude.jh", "tool/cc", "tool/ld", "tool/llvm", "out/jihoo",
        ):
            self.write(path)
        self.write(SEED, FAKE).chmod(0o700)

    def write(self, name, data="original"):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)
        return path

    def calls(self):
        path = self.root / "calls"
        return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []

    def dev(self, *args, status=0):
        result = subprocess.run([sys.executable, "scripts/dev.py", *args], cwd=self.root,
                                env=self.env, capture_output=True, text=True, timeout=5)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        return result.stdout

    def test_help_and_invalid_args_do_not_build(self):
        alias = self.root / "tests/run/alias.jh"
        alias.symlink_to("a.jh")
        self.write("tests/verify/removed.jh")
        for args in (["--cache"], ["--"], ["run"], ["tests/run/missing.jh"],
                     [CASE, "tests/run/missing.jh"], ["tests/verify/removed.jh"], ["compiler/main.jh"], ["./" + CASE],
                     [str(self.root / CASE)], [str(alias.relative_to(self.root))]):
            self.dev(*args, status=2)
        self.env.pop("GRAFT_ENV")
        help_text = self.dev("--help")
        for text in ("CASE.jh", "-O0", "tinyasm", "ordinary backend"):
            self.assertIn(text, help_text)
        self.dev(status=2)
        self.assertEqual(self.calls(), [])
        self.assertFalse((self.root / "out/.dev").exists())

    def test_no_cases_builds_only_compiler_then_reuses_it(self):
        del self.env["JIHOO_THREADS"]
        output = self.dev()
        self.assertIn("build out/dev-jihoo", output)
        self.assertIn("seed, tinyasm, -O0", output)
        self.assertIn("reuse out/dev-jihoo", self.dev())
        [(kind, args, env, cpus)] = self.calls()
        self.assertEqual((kind, args[:-2]), ("seed", ["build", "-O0", "compiler/main.jh"]))
        self.assertEqual(env["JIHOO_BACKEND"], "tinyasm")
        self.assertEqual((env["JIHOO_THREADS"], len(cpus)), ("1", 1))
        self.assertFalse((self.root / "out/dev-runner").exists())
        self.assertEqual((self.root / "out/jihoo").read_text(), "original")
        self.assertEqual((self.root / "out/.dev").stat().st_mode & 0o777, 0o700)

    def test_exact_cases_runner_reuse_and_failure(self):
        self.dev(CASE, OTHER)
        del self.env["GRAFT_HOST_SOCK"]
        self.env["JIHOO_TEST"] = "another filter"
        self.write("fail-run")
        self.dev(OTHER, CASE, status=17)
        calls = self.calls()
        self.assertEqual([row[0] for row in calls], ["seed", "seed", "runner", "runner"])
        self.assertEqual([row[1][-3] for row in calls[:2]], ["compiler/main.jh", "tests/runner.jh"])
        self.assertEqual(calls[2][1], ["--cache", "--case", CASE, OTHER])
        self.assertEqual(calls[3][1], ["--cache", "--case", OTHER, CASE])
        self.assertEqual(calls[2][2], calls[3][2])
        for kind, _, env, cpus in calls:
            self.assertEqual(env["JIHOO_PATH"], str(self.root / "lib"))
            self.assertEqual(len(cpus), 1)
            for key in ("JIHOO_TEST", "GRAFT_HOST_SOCK", "JIHOO_NO_ELAB", "JIHOO_TEST_CACHE"):
                self.assertNotIn(key, env)
            if kind == "seed":
                self.assertEqual(env["JIHOO_BACKEND"], "tinyasm")
                self.assertNotIn("JIHOO_TEST_OPT", env)
            else:
                self.assertNotIn("JIHOO_BACKEND", env)
                self.assertEqual(env["JIHOO_TEST_OPT"], "-O3")
        self.assertEqual(calls[2][2]["JIHOO_CACHE_DIR"], "out/.dev/compiler-cache")
        self.assertNotIn("JIHOO_CACHE_DIR", calls[0][2])

    def test_explicit_tinyasm_seed_without_graft_or_llvm(self):
        for key in ("GRAFT_ENV", "INPUT_JIHOO_SEED", "JIHOO_LLVM", "JIHOO_CC", "JIHOO_LD"):
            del self.env[key]
        for file in ("bootstrap/seed-cc", "bootstrap/seed-driver", "graft.graft", "graft.lock",
                     "bootstrap/VERSION", "tool/llvm"):
            (self.root / file).unlink()
        self.env["JIHOO_DEV_SEED"] = str(self.root / SEED)
        self.assertIn("seed, tinyasm, -O0", self.dev(CASE))
        self.assertIn("reuse out/dev-jihoo", self.dev(CASE))
        calls = self.calls()
        self.assertEqual([call[0] for call in calls], ["seed", "seed", "runner", "runner"])
        for kind, _, env, _ in calls:
            self.assertNotIn("JIHOO_LLVM", env)
            self.assertNotIn("JIHOO_CC", env)
            self.assertNotIn("JIHOO_LD", env)
            self.assertEqual(env.get("JIHOO_BACKEND"), "tinyasm" if kind == "seed" else None)
        for bad in (SEED, str(self.root / "missing"), str(self.root / "out/dev-jihoo")):
            self.env["JIHOO_DEV_SEED"] = bad
            self.dev(status=2)
        self.assertEqual(calls, self.calls())

    def test_tinyasm_seed_tracks_only_explicit_tool_overrides(self):
        self.env["JIHOO_DEV_SEED"] = str(self.root / SEED)
        ld = self.env.pop("JIHOO_LD")
        self.dev(CASE)
        for _, _, env, _ in self.calls():
            self.assertEqual(env["JIHOO_CC"], self.env["JIHOO_CC"])
            self.assertNotIn("JIHOO_LD", env)
        self.write("tool/ld", "unused")
        self.assertIn("reuse out/dev-jihoo", self.dev())
        self.write("tool/cc", "updated")
        self.assertIn("build out/dev-jihoo", self.dev())
        self.env["JIHOO_LD"] = ld
        self.assertIn("build out/dev-jihoo", self.dev())
        self.assertEqual(self.calls()[-1][2]["JIHOO_LD"], ld)
        self.write("tool/ld", "updated")
        self.assertIn("build out/dev-jihoo", self.dev())

    def test_graft_build_uses_tinyasm_without_cc_or_llvm(self):
        del self.env["JIHOO_CC"]
        del self.env["JIHOO_LD"]
        del self.env["JIHOO_LLVM"]
        (self.root / "tool/llvm").unlink()
        self.assertIn("seed, tinyasm, -O0", self.dev(CASE))
        for _, _, env, _ in self.calls():
            self.assertNotIn("JIHOO_CC", env)
            self.assertNotIn("JIHOO_LD", env)
            self.assertNotIn("JIHOO_LLVM", env)

    def test_cpu_override_clamps_and_is_not_a_build_input(self):
        self.dev()
        self.env["JIHOO_THREADS"] = "999999"
        self.dev(CASE)
        calls = self.calls()
        self.assertEqual([row[0] for row in calls], ["seed", "seed", "runner"])
        for _, _, env, cpus in calls[1:]:
            self.assertEqual(set(cpus), os.sched_getaffinity(0))
            self.assertEqual(int(env["JIHOO_THREADS"]), len(cpus))
        self.env["JIHOO_THREADS"] = "0"
        self.dev(status=2)
        self.assertEqual(calls, self.calls())

    def test_invalidation_and_scope(self):
        def builds(*expected):
            before = len(self.calls())
            self.dev(CASE)
            self.assertEqual([row[1][-3] for row in self.calls()[before:] if row[0] == "seed"],
                             list(expected))

        both = ("compiler/main.jh", "tests/runner.jh")
        builds(*both)
        self.write(CASE, "updated fixture")
        self.write("docs/page.md", "new documentation")
        self.write("bootstrap/README.md", "seed documentation")
        builds()
        # Equal file size and unchanged mtime do not hide a semantic change.
        inc = self.root / "tests/incremental.jh"
        before = inc.stat()
        inc.write_text("modified")
        os.utime(inc, ns=(before.st_atime_ns, before.st_mtime_ns))
        builds("tests/runner.jh")
        shadow = self.write("compiler/std/prelude.jh")
        builds("compiler/main.jh")
        shadow.unlink()
        builds("compiler/main.jh")
        self.write("tests/std/prelude.jh")
        builds("tests/runner.jh")
        for name in ("lib/std/prelude.jh", "seed/share/jihoo/lib/std/prelude.jh",
                     "bootstrap/seed-cc", "bootstrap/seed-driver", "graft.graft", "graft.lock",
                     "bootstrap/VERSION", "tool/cc"):
            with self.subTest(name=name):
                self.write(name, "new version")
                builds(*both)
        self.write(SEED, FAKE + "\n# a different seed\n")
        builds(*both)

    def test_reuse_depends_on_recipe_not_helper_text(self):
        source = HELPER.read_text()
        self.dev()
        self.write("scripts/dev.py", source + "\n# Help or implementation-only edit.\n")
        self.assertIn("reuse out/dev-jihoo", self.dev())
        source = source.replace('"-O0"', '"-O1"')
        self.write("scripts/dev.py", source)
        self.assertIn("build out/dev-jihoo", self.dev())
        self.write("scripts/dev.py", source.replace('BUILD_BACKEND = "tinyasm"', 'BUILD_BACKEND = "llvm"'))
        self.assertIn("build out/dev-jihoo", self.dev())
        self.assertEqual([call[1][1] for call in self.calls()], ["-O0", "-O1", "-O1"])
        self.assertEqual([call[2]["JIHOO_BACKEND"] for call in self.calls()], ["tinyasm", "tinyasm", "llvm"])

    def test_build_failure_or_missing_artifact_does_not_run_stale_executable(self):
        self.dev(CASE)
        compiler = self.root / "out/dev-jihoo"
        previous = compiler.read_bytes()
        self.write("compiler/main.jh", "new source")
        for marker, status in (("fail-build", 31), ("omit-output", 2), ("edit-during-build", 2)):
            flag = self.write(marker)
            before = len(self.calls())
            self.dev(CASE, status=status)
            self.assertEqual([row[0] for row in self.calls()[before:]], ["seed"])
            self.assertEqual(compiler.read_bytes(), previous)
            flag.unlink()
        compiler.unlink()
        (self.root / "out/dev-runner").write_text("not the recorded runner")
        before = len(self.calls())
        self.dev(CASE)
        self.assertEqual([row[0] for row in self.calls()[before:]], ["seed", "seed", "runner"])

    def test_invocations_are_serialized_through_runner(self):
        self.write("hold")
        cmd = [sys.executable, "scripts/dev.py", CASE]
        with subprocess.Popen(cmd, cwd=self.root, env=self.env, stdout=subprocess.DEVNULL) as first:
            # Wait for the first fake runner to start, then contend for the lock.
            deadline = time.monotonic() + 3
            while not any(row[0] == "runner" for row in self.calls()):
                self.assertLess(time.monotonic(), deadline)
                time.sleep(0.01)
            self.dev(CASE)
            self.assertEqual(first.wait(timeout=3), 0)
        self.assertEqual([row[0] for row in self.calls()],
                         ["seed", "seed", "runner", "done", "runner", "done"])

    def test_bare_tool_names_resolve_on_system_path(self):
        self.env["JIHOO_CC"] = "true"
        self.env["JIHOO_LD"] = "false"
        self.dev()
        [(_, _, env, _)] = self.calls()
        self.assertEqual(env["JIHOO_CC"], shutil.which("true", path="/usr/bin:/bin"))
        self.assertEqual(env["JIHOO_LD"], shutil.which("false", path="/usr/bin:/bin"))
        for bad in ("./clang-23", "sub/clang-23", "definitely-missing-jihoo-cc"):
            self.env["JIHOO_CC"] = bad
            self.dev(status=2)


if __name__ == "__main__":
    unittest.main()
