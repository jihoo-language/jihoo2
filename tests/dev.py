#!/usr/bin/env python3
"""Run the Jihoo dev tool offline with controlled build, test and seed fixtures."""

import hashlib
import io
import json
import tarfile
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile
import time
import unittest


ROOT = Path(__file__).resolve().parents[1]
CASE = "tests/run/a.jh"
OTHER = "tests/fail/space name.jh"
SEED = "seed/bin/jihoo"
FAKE = """\
#!/usr/bin/python3
import json, os, shutil, sys, time
from pathlib import Path

args = sys.argv[1:]
if args[0] == "build" and "scripts/dev.jh" in args:
    shutil.copy("driver", args[-1])
    sys.exit(0)
building = Path(sys.argv[0]).name in ("jihoo", "stage1", "stage2")
if args[0] == 'deps':
    if '--inputs-batch' in args:
        for case in args[args.index('--') + 1:]:
            files = [case, "lib/std/prelude.jh"]
            if case.startswith("tests/run/"):
                files.append("lib/std/local.jh")
            print(json.dumps(files))
    else:
        shadow = Path(args[1]).parent / "std/prelude.jh"
        files = [args[1], shadow if shadow.exists() else "lib/std/prelude.jh"]
        if args[1] == 'tests/runner.jh':
            files.append("tests/incremental.jh")
        for path in files:
            print(Path(path).resolve())
    sys.exit(0)

with open('calls', 'a') as f:
    print(json.dumps(['seed' if building else 'runner', args, dict(os.environ),
                      sorted(os.sched_getaffinity(0))]), file=f)
if building and args[0] == "run":
    assert args[1:3] == ["tests/runner.jh", "--"]
    assert os.environ["JIHOO_BATCH"] == "1"
    assert os.environ["JIHOO_COMPILER"] == "out/jihoo"
    sys.exit(0)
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
    if dest.name == "stage3" and Path("mismatch").exists():
        dest.write_text("wrong image")
    dest.chmod(0o755)
else:
    assert args[:2] == ["--cache", "--case"] or args[0] == "--case", args
    assert os.environ["JIHOO_BATCH"] == "1"
    if Path("busy").exists():
        start_wall, start_cpu = time.monotonic(), time.process_time()
        Path("working").write_text(str(os.getpid()))
        while time.process_time() - start_cpu < 0.45:
            pass
        Path("usage").write_text(str((time.process_time() - start_cpu) / (time.monotonic() - start_wall)))
    assert os.environ['JIHOO_COMPILER'] == 'out/dev-jihoo'
    if Path('hold').exists():
        time.sleep(0.4)
        with open('calls', 'a') as f:
            print(json.dumps(['done']), file=f)
    if Path('fail-run').exists():
        sys.exit(17)
"""


class DevTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # The real, bundled compiler builds the Jihoo manager once. Each
        # test substitutes only the programs that manager invokes.
        cls.checkout = Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
        shutil.copy(ROOT / "dev", cls.checkout)
        for name in ("bootstrap", "lib"):
            shutil.copytree(ROOT / name, cls.checkout / name)
        (cls.checkout / "scripts").mkdir()
        for path in (ROOT / "scripts").glob("*.jh"):
            shutil.copy(path, cls.checkout / "scripts")
        cls.environment = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
        (cls.checkout / "hello.jh").write_text("fn main() {}\n")
        cls.build_driver()
        shutil.copy(cls.checkout / "out/.dev/driver", cls.checkout / "driver")

    @classmethod
    def build_driver(cls):
        subprocess.run(["./dev", "--fast", "check", "hello.jh"], cwd=cls.checkout,
                       env=cls.environment, check=True, timeout=90)

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        shutil.copy(ROOT / "dev", self.root)
        shutil.copy(self.checkout / "driver", self.root)
        (self.root / "scripts").mkdir()
        for source in (ROOT / "scripts").glob("*.jh"):
            shutil.copy(source, self.root / "scripts")
        self.write("lib/jihoo/json.jh")
        self.env = {
            **self.environment,
            "JIHOO_DEV_SEED": str(self.root / SEED),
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
            "TRANSIENT": "/unused/one",
        }
        for path in (
            "tests/cache-pure.txt", "tests/batch.jh", "lib/std/local.jh",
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
        result = subprocess.run(["./dev", *args], cwd=self.root,
                                env=self.env, capture_output=True, text=True, timeout=5)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        return result.stdout if "--list" in args else result.stdout + result.stderr

    def test_help_and_invalid_args_do_not_build(self):
        alias = self.root / "tests/run/alias.jh"
        alias.symlink_to("a.jh")
        self.write("tests/verify/removed.jh")
        for args in (["--cache"], ["--"], ["run"], ["tests/run/missing.jh"],
                     [CASE, "tests/run/missing.jh"], ["tests/verify/removed.jh"], ["compiler/main.jh"], ["./" + CASE],
                     [str(self.root / CASE)], [str(alias.relative_to(self.root))]):
            self.dev(*args, status=2)
        self.env.pop("JIHOO_DEV_SEED")
        help_text = self.dev("--help")
        for text in ("CASE.jh", "-O0", "tinyasm", "ordinary backend"):
            self.assertIn(text, help_text)
        self.assertFalse((self.root / "out/dev-jihoo").exists())
        self.dev(status=2)
        self.assertEqual(self.calls(), [])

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
        del self.env["TRANSIENT"]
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
            for key in ("JIHOO_TEST", "TRANSIENT", "JIHOO_NO_ELAB", "JIHOO_TEST_CACHE"):
                self.assertNotIn(key, env)
            if kind == "seed":
                self.assertEqual(env["JIHOO_BACKEND"], "tinyasm")
                self.assertNotIn("JIHOO_TEST_OPT", env)
            else:
                self.assertNotIn("JIHOO_BACKEND", env)
                self.assertEqual(env["JIHOO_TEST_OPT"], "-O3")
        self.assertEqual(calls[2][2]["JIHOO_CACHE_DIR"], "out/.dev/compiler-cache")
        self.assertNotIn("JIHOO_CACHE_DIR", calls[0][2])

    def test_explicit_tinyasm_seed_without_linker_overrides(self):
        for key in ("JIHOO_LLVM", "JIHOO_CC", "JIHOO_LD"):
            del self.env[key]
        for file in ("bootstrap/VERSION", "tool/llvm"):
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

    def test_bundled_seed_is_verified_and_repaired(self):
        for key in ("JIHOO_DEV_SEED", "JIHOO_LLVM", "JIHOO_CC", "JIHOO_LD"):
            del self.env[key]
        host = platform.machine()
        archive = self.root / f"bootstrap/jihoo-{host}-linux.tar.gz"
        with tarfile.open(archive, "w:gz") as tar:
            entry = tarfile.TarInfo(f"jihoo-v0.6.0-{host}-linux/bin/jihoo")
            entry.size, entry.mode = len(FAKE.encode()), 0o755
            tar.addfile(entry, io.BytesIO(FAKE.encode()))
            library = tarfile.TarInfo(f"jihoo-v0.6.0-{host}-linux/share/jihoo/lib")
            library.type = tarfile.DIRTYPE
            tar.addfile(library)
        self.write("bootstrap/VERSION", "0.6.0")
        self.write("bootstrap/SHA256SUMS", hashlib.sha256(archive.read_bytes()).hexdigest() +
                   "  " + archive.name + "\n")
        self.dev(CASE)
        seed = self.root / "out/.dev/jihoo"
        for _, _, env, _ in self.calls():
            self.assertTrue({"JIHOO_CC", "JIHOO_LD", "JIHOO_LLVM"}.isdisjoint(env))
        seed.write_text("damaged")
        self.assertIn("reuse out/dev-jihoo", self.dev())
        self.assertEqual(seed.read_text(), FAKE)
        archive.write_bytes(b"corrupt")
        self.dev(status=2)
        self.assertEqual(len(self.calls()), 3)

    def test_affected_only_advances_after_success(self):
        self.assertEqual(self.dev("test", "--list", "a").splitlines(), [CASE])
        self.assertEqual(self.calls(), [])
        self.assertEqual(set(self.dev("test", "--list").splitlines()), {CASE, OTHER})
        self.assertFalse(self.calls()[-1][0] == "runner")
        self.dev("test")
        self.assertIn("no affected", self.dev("test"))
        self.write("lib/std/local.jh", "case changed")
        self.assertIn(CASE, self.dev("test", "--list"))
        self.assertNotIn(OTHER, self.dev("test", "--list"))
        marker = self.write("fail-run")
        self.dev("test", status=17)
        marker.unlink()
        self.dev("test")
        self.assertEqual(self.calls()[-1][1], ["--cache", "--case", CASE])
        self.assertIn("no affected", self.dev("test"))
        self.write("tests/run/new.jh")
        self.dev("test")
        self.assertEqual(self.calls()[-1][1], ["--cache", "--case", "tests/run/new.jh"])
        self.dev("test", "a")
        self.assertEqual(self.calls()[-1][1], ["--cache", "--case", CASE])
        self.dev("test", "--all")
        self.assertEqual(self.calls()[-1][1][0], "--case")
        self.write("tool/cc", "different driver")
        self.assertIn(CASE, self.dev("test", "--list"))

    def test_explicit_seed_without_tool_overrides(self):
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
        runner_shadow = self.write("tests/std/prelude.jh")
        builds("tests/runner.jh")
        runner_shadow.unlink()
        builds("tests/runner.jh")
        self.write("compiler/unrelated.jh")
        builds()
        for name in ("lib/std/local.jh", "seed/share/jihoo/lib/std/prelude.jh",
                     "bootstrap/VERSION"):
            self.write(name, "unused")
            builds()
        for name in ("lib/std/prelude.jh", "tool/cc"):
            with self.subTest(name=name):
                self.write(name, "new version")
                builds(*both)
        self.write(SEED, FAKE + "\n# a different seed\n")
        builds(*both)

    def test_reuse_depends_on_recipe_not_helper_text(self):
        self.dev()
        self.write("scripts/dev.jh", "// Help or implementation-only edit.")
        self.assertIn("reuse out/dev-jihoo", self.dev())
        # Recompile an alternate recipe using the pinned compiler and
        # verify that it invalidates a build made by the original recipe.
        path = self.checkout / "scripts/dev_build.jh"
        original = path.read_text()
        try:
            path.write_text(original.replace('BUILD_OPT = "-O0"', 'BUILD_OPT = "-O1"'))
            self.build_driver()
            shutil.copy(self.checkout / "out/.dev/driver", self.root)
            self.write("scripts/dev.jh", "// Recipe was changed.")
            self.assertIn("build out/dev-jihoo", self.dev())
        finally:
            path.write_text(original)
        self.assertEqual([call[1][1] for call in self.calls()], ["-O0", "-O1"])

    def test_quiet_budget_and_interrupt(self):
        self.dev(CASE)
        self.write("busy")
        self.dev("--quiet", CASE)
        fraction = float((self.root / "usage").read_text())
        self.assertGreater(fraction, 0)
        self.assertLess(fraction, 0.65)
        (self.root / "working").unlink()
        del self.env["JIHOO_THREADS"]
        with subprocess.Popen(["./dev", CASE], cwd=self.root, env=self.env,
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) as job:
            deadline = time.monotonic() + 5
            while not (self.root / "working").is_file():
                self.assertLess(time.monotonic(), deadline)
                time.sleep(0.01)
            time.sleep(0.06)
            job.terminate()
            self.assertEqual(job.wait(timeout=3), 143)
        # A stopped runner must not keep the checkout locked.
        (self.root / "busy").unlink()
        self.dev(CASE)

    def test_bootstrap_only_publishes_after_comparison(self):
        marker = self.write("mismatch")
        self.dev("bootstrap", status=1)
        self.assertEqual((self.root / "out/jihoo").read_text(), "original")
        marker.unlink()
        self.assertIn("identical stage 2 and stage 3", self.dev("bootstrap"))
        self.assertEqual((self.root / "out/jihoo").read_text(), FAKE)
        for _, args, env, _ in self.calls():
            self.assertEqual(args[:4], ["build", "--no-cache", "-O2", "compiler/main.jh"])
            self.assertNotIn("JIHOO_CACHE_DIR", env)

    def test_suites_use_verified_compiler(self):
        self.dev("test", "--suite", "check", "--suite", "fail")
        self.assertEqual(len(self.calls()), 4)
        self.assertEqual(self.calls()[-1][1], ["run", "tests/runner.jh", "--", "check", "fail"])
        self.dev("test", "--full")
        self.assertEqual(len(self.calls()), 5)
        self.assertEqual(self.calls()[-1][1], ["run", "tests/runner.jh", "--"])
        self.write("compiler/main.jh", "edited")
        self.dev("test", "--suite", "run")
        self.assertEqual(len(self.calls()), 9)
        self.dev("bootstrap")
        self.assertEqual(len(self.calls()), 12)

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
        cmd = ["./dev", CASE]
        with subprocess.Popen(cmd, cwd=self.root, env=self.env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) as first:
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
