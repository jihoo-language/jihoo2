#!/usr/bin/env python3
"""Build a local compiler with a seed and optionally run exact cases."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
STATE = Path("out/.dev")
BUILD = ("build", "-O0")
BUILD_BACKEND = "tinyasm"
# Bump for build changes not already represented by the flags, env or inputs.
BUILD_RECIPE = 1
SYSTEM_PATH = "/usr/bin:/bin"
# These are runner data, not loader roots. Keep runner imports outside them.
FIXTURES = frozenset("diagnostics fail ffi format run selfhost test uefi".split())


def arguments():
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="With no cases, only build or reuse out/dev-jihoo. "
        f"Private builds use {' '.join(BUILD)} with the graft seed's {BUILD_BACKEND} backend. "
        "To work outside graft, set JIHOO_DEV_SEED to the absolute path "
        "of a tinyasm-capable jihoo executable. JIHOO_CC and JIHOO_LD are optional. "
        "The new compiler checks selected cases with its ordinary backend. "
        "Name files in tests/{run,test,fail}, examples/, or lib/ (with #[test]) "
        "relative to the checkout. JIHOO_THREADS overrides the one-CPU default.",
        allow_abbrev=False,
    )
    parser.add_argument("cases", metavar="CASE.jh", nargs="*")
    cases = parser.parse_args().cases
    if not cases and len(sys.argv) != 1:
        parser.error("expected a case path")
    for name in cases:
        # Cheap preflight only; the runner owns validation and dispatch.
        parts = name.split("/")
        direct_suite = (len(parts) == 3 and parts[0] == "tests"
                        and parts[1] in {"run", "test", "fail"})
        if not (direct_suite or (len(parts) == 2 and parts[0] == "examples")
                or (len(parts) >= 2 and parts[0] == "lib")):
            parser.error(f"unsupported case path: {name}")
        path = ROOT / name
        if (any(part in {"", ".", ".."} for part in parts) or path.suffix != ".jh"
                or not path.is_file() or path.resolve() != path):
            parser.error(f"not a canonical .jh file in this checkout: {name}")
    return cases


def cpu_budget():
    try:
        n = int(os.environ.get("JIHOO_THREADS", "1"))
        if n < 1:
            raise ValueError
    except ValueError:
        raise ValueError("JIHOO_THREADS must be a positive integer") from None
    cpus = sorted(os.sched_getaffinity(0))[:n]
    os.sched_setaffinity(0, cpus)
    os.nice(5)
    return str(len(cpus))


def resolve_tool(key, value):
    if not value:
        raise ValueError(f"expected {key} from graft develop")
    path = Path(value)
    if path.is_absolute():
        return path
    if "/" in value:
        raise ValueError(f"expected an absolute path or tool name for {key}: {value}")
    found = shutil.which(value, path=SYSTEM_PATH)
    if not found:
        raise ValueError(f"{key} tool not found on {SYSTEM_PATH}: {value}")
    return Path(found)


def environment(threads):
    # Do not use a `jihoo` found on PATH, or inherit alternate import roots,
    # backend switches, linker overrides (LIBRARY_PATH, etc.) or cache knobs.
    env = {"PATH": SYSTEM_PATH, "LC_ALL": "C", "JIHOO_PATH": str(ROOT / "lib"),
           "JIHOO_THREADS": threads}
    if "JIHOO_DEV_SEED" in os.environ:
        seed = Path(os.environ["JIHOO_DEV_SEED"])
        if not seed.is_absolute():
            raise ValueError("JIHOO_DEV_SEED must be an absolute path")
        if seed.resolve() in (ROOT / "out/dev-jihoo", ROOT / "out/dev-runner"):
            raise ValueError("JIHOO_DEV_SEED must be separate from the dev outputs")
    else:
        if os.environ.get("GRAFT_ENV") != "1":
            raise ValueError("run this helper inside graft develop or set JIHOO_DEV_SEED")
        root = Path(os.environ.get("INPUT_JIHOO_SEED", ""))
        if not root.is_absolute():
            raise ValueError("expected an absolute INPUT_JIHOO_SEED from graft develop")
        seed = root / "bin/jihoo"
    for key in ("JIHOO_CC", "JIHOO_LD"):
        # Leave tool discovery to the standalone compiler unless overridden.
        if key in os.environ:
            env[key] = str(resolve_tool(key, os.environ.get(key, "")))
    if not executable(seed):
        raise ValueError(f"seed is not executable: {seed}")
    return seed, env


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def executable(path):
    return path.is_file() and os.access(path, os.X_OK)


def sources(path, excluded=(), ancestors=()):
    # Follow source aliases and record their resolved paths, which the loader
    # uses to deduplicate modules. Refuse loops rather than miss shadow files.
    real = path.resolve(strict=True)
    if real in ancestors:
        raise ValueError(f"source directory loop: {path}")
    for child in sorted(path.iterdir()):
        if child.name in excluded:
            continue
        if child.suffix == ".jh":
            resolved = child.resolve()
            yield str(child), str(resolved), digest(child) if child.is_file() else None
        if child.is_dir():
            yield from sources(child, ancestors=(*ancestors, real))


def fallback(seed):
    # Cover the first library beside or above the seed, in addition to the
    # explicit JIHOO_PATH and local imports.
    for parent in seed.resolve().parents:
        for relative in ("lib", "share/jihoo/lib"):
            path = parent / relative
            if (path / "std/prelude.jh").exists():
                return list(sources(path))
    return []


def tool_identity(path):
    # Check the selected files without re-reading the compiler and linker.
    real = path.resolve(strict=True)
    info = real.stat()
    if not stat.S_ISREG(info.st_mode):
        raise ValueError(f"not a toolchain file: {path}")
    return str(real), info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns


def fingerprint(parts):
    return hashlib.sha256(json.dumps(parts, sort_keys=True).encode()).hexdigest()


def signatures(seed, env, cases):
    config = [seed]
    tools = [Path(env[k]) for k in ("JIHOO_CC", "JIHOO_LD") if k in env]
    if "JIHOO_DEV_SEED" not in os.environ:
        # The v0.5.0 adapter uses GNU ld for the seed link.
        # Other Graft environments may hard-link ld and change its ctime.
        config.append(Path("/usr/bin/ld"))
        config.extend([Path("bootstrap/seed-cc"), Path("bootstrap/seed-driver"),
                       Path("graft.graft"), Path("graft.lock"), Path("bootstrap/VERSION"),
                       Path("bootstrap/SHA256SUMS"),
                       Path(f"bootstrap/jihoo-{os.uname().machine}-linux.tar.gz")])
    # CPU count affects scheduling, not build semantics.
    settings = {k: v for k, v in env.items() if k != "JIHOO_THREADS"}
    common = fingerprint([BUILD_RECIPE, BUILD, settings, [(str(p), digest(p)) for p in config],
                          [tool_identity(p) for p in tools],
                          list(sources(Path("lib"))), fallback(seed)])
    jobs = [("dev-jihoo", "compiler/main.jh", ())]
    if cases:
        jobs.append(("dev-runner", "tests/runner.jh", FIXTURES))
    for name, source, excluded in jobs:
        tree = sources(Path(source).parent, excluded)
        yield name, source, fingerprint([common, name, source, list(tree)])


def ensure(name, source, key, seed, env, lock, check_inputs):
    target = Path("out") / name
    stamp = STATE / (name + ".key")
    if not target.is_symlink() and executable(target) and stamp.is_file():
        if stamp.read_text(encoding="ascii", errors="replace") == f"{key} {digest(target)}\n":
            print(f"reuse {target}", flush=True)
            return
    print(f"build {target} from {source} (seed, {env['JIHOO_BACKEND']}, {' '.join(BUILD[1:])})", flush=True)
    with tempfile.TemporaryDirectory(prefix="build-", dir=STATE) as staging:
        staged = Path(staging) / name
        subprocess.run([seed, *BUILD, source, "-o", staged], env=env, check=True, pass_fds=(lock,))
        if staged.is_symlink() or not executable(staged) or not staged.stat().st_size:
            raise ValueError(f"the seed did not produce an executable for {source}")
        staged.chmod(0o700)
        staged_stamp = Path(staging) / "key"
        staged_stamp.write_text(f"{key} {digest(staged)}\n", encoding="ascii")
        check_inputs()
        staged.replace(target)
        staged_stamp.replace(stamp)


def main():
    cases = arguments()
    try:
        os.chdir(ROOT)
        seed, env = environment(cpu_budget())
        build_env = dict(env, JIHOO_BACKEND=BUILD_BACKEND)
        test_opt = os.environ.get("JIHOO_TEST_OPT", "-O0")
        if cases and test_opt not in {"-O0", "-O1", "-O2", "-O3"}:
            raise ValueError("JIHOO_TEST_OPT must be -O0, -O1, -O2 or -O3")
        os.umask(0o077)
        STATE.mkdir(mode=0o700, parents=True, exist_ok=True)
        if STATE.is_symlink():
            raise ValueError(f"not a private directory: {STATE}")
        STATE.chmod(0o700)
        with (STATE / "lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            builds = list(signatures(seed, build_env, cases))
            for _, source, _ in builds:
                if not Path(source).is_file():
                    raise ValueError(f"missing build source: {source}")

            def check_inputs():
                if builds != list(signatures(seed, build_env, cases)):
                    raise ValueError("build inputs changed during the build; please retry")

            for build in builds:
                ensure(*build, seed, build_env, lock.fileno(), check_inputs)
            if cases:
                # The runner hashes most of its environment. Pass stable settings
                # rather than session-specific graft variables or JIHOO_TEST.
                env.update(JIHOO_COMPILER="out/dev-jihoo", JIHOO_TEST_OPT=test_opt,
                           JIHOO_CACHE_DIR=str(STATE / "compiler-cache"))
                subprocess.run(["out/dev-runner", "--cache", "--case", *cases], env=env,
                               check=True, pass_fds=(lock.fileno(),))
    except subprocess.CalledProcessError as error:
        return error.returncode if error.returncode >= 0 else 128 - error.returncode
    except (OSError, ValueError, RuntimeError) as error:
        print(f"dev.py: {error}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        return 130
    return 0


if __name__ == "__main__":
    sys.exit(main())
