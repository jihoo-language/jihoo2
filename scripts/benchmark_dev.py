#!/usr/bin/env python3
"""Measure compiler CPU time for identical standalone and batched jobs on Linux.

The default sample checks negative cases in text and JSON. --edits also
checks a private copy of the compiler, changes one byte and checks it twice.
Both measurements pin one CPU and leave the local pass cache alone.
"""

import argparse
import json
import os
from pathlib import Path
import resource
import select
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def timed(run):
    start = cpu(), time.monotonic()
    result = run()
    return result, {"cpu_seconds": round(cpu() - start[0], 6), "wall_seconds": round(time.monotonic() - start[1], 6)}


def diagnostics(compiler, env, files):
    jobs = [["check", str(path), *options] for path in files
            for options in ([], ["--error-format=json"])]

    def direct():
        return [subprocess.run([compiler, *job], capture_output=True, env=env, timeout=60)
                for job in jobs]

    def batch():
        records = "".join(json.dumps(job) + "\n" for job in jobs).encode()
        result = subprocess.run([compiler, "daemon"], input=records, capture_output=True, env=env,
                                timeout=600, check=True)
        if result.stderr:
            raise RuntimeError(result.stderr.decode())
        return [json.loads(line) for line in result.stdout.splitlines()]

    expected, cli = timed(direct)
    replies, service = timed(batch)
    for job, before, after in zip(jobs, expected, replies, strict=True):
        if (before.returncode != 1 or not before.stderr or
                (before.returncode, before.stdout, before.stderr) !=
                (after["status"], after["stdout"].encode(), after["stderr"].encode())):
            raise RuntimeError(f"unexpected result for {job}: {before} vs {after}")
    return {"jobs": len(jobs), "cli": cli, "service": service,
            "modules_reused": sum(r["reused"] for r in replies),
            "diagnostics_reused": sum(r["diagnostic_hit"] for r in replies),
            "cpu_reduction_percent": round(100 * (1 - service["cpu_seconds"] / cli["cpu_seconds"]), 2)}


def live_cpu(pid):
    # A running child's resource usage is not in RUSAGE_CHILDREN until exit.
    # The rest of stat starts with field 3 after the parenthesized process name.
    fields = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()
    return (int(fields[11]) + int(fields[12])) / os.sysconf("SC_CLK_TCK")


def edits(compiler, env):
    report = {}
    with tempfile.TemporaryDirectory(prefix="jihoo-edit-") as tmp:
        source = Path(tmp) / "main.jh"
        original = Path("compiler/main.jh").read_bytes()
        if not original.startswith(b"// "):
            raise RuntimeError("expected a leading source comment")
        source.write_bytes(original)
        job = json.dumps(["check", "-I", "compiler", str(source)]).encode() + b"\n"
        with subprocess.Popen([compiler, "daemon"], env=env, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as proc:
            try:
                for name in ("cold", "edited", "unchanged"):
                    if name == "edited":
                        previous = source.stat()
                        source.write_bytes(b"//!" + original[3:])
                        os.utime(source, ns=(previous.st_atime_ns, previous.st_mtime_ns))
                    start = live_cpu(proc.pid), time.monotonic()
                    proc.stdin.write(job)
                    proc.stdin.flush()
                    if not select.select([proc.stdout], [], [], 120)[0]:
                        raise TimeoutError(name)
                    result = json.loads(proc.stdout.readline())
                    elapsed = live_cpu(proc.pid) - start[0], time.monotonic() - start[1]
                    if (result["status"] or result["stdout"] or result["stderr"] or
                            result["mir_hit"] != (name == "unchanged") or
                            (name == "edited" and not result["reused"])):
                        raise RuntimeError(f"unexpected {name} result: {result}")
                    report[name] = {"cpu_seconds": round(elapsed[0], 6), "wall_seconds": round(elapsed[1], 6),
                                    "modules_reused": result["reused"], "mir_hit": result["mir_hit"]}
                proc.stdin.close()
                if proc.wait(timeout=20):
                    raise RuntimeError("daemon exited unsuccessfully")
            finally:
                if proc.poll() is None:
                    proc.kill()
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "out/jihoo")
    parser.add_argument("--count", type=int, default=16, help="negative cases to sample")
    parser.add_argument("--edits", action="store_true", help="also measure compiler source edits")
    parser.add_argument("--json", type=Path, help="save the measurements")
    args = parser.parse_args()
    compiler = args.compiler.resolve()
    destination = args.json.resolve() if args.json else None
    os.chdir(ROOT)
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    env = {"PATH": "/no-tools", "LC_ALL": "C", "JIHOO_PATH": str(ROOT / "lib"),
           "JIHOO_THREADS": "1", "JIHOO_LLVM": "/no-libllvm.so", "JIHOO_BACKEND": "tinyasm"}
    files = sorted(Path("tests/fail").glob("*.jh"))
    if not 1 <= args.count <= len(files):
        parser.error(f"--count must be between 1 and {len(files)}")
    sample = [files[i * len(files) // args.count] for i in range(args.count)]
    report = {"compiler": str(compiler), "files": [str(path) for path in sample],
              "diagnostics": diagnostics(compiler, env, sample)}
    if args.edits:
        report["edits"] = edits(compiler, env)
    text = json.dumps(report, indent=2) + "\n"
    if destination:
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
