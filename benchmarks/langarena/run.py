#!/usr/bin/env python3
"""Builds the LangArena ports with jihoo, runs each RUNS times and prints the
best time of each benchmark, next to LangArena's own C build when given one.

    python3 benchmarks/langarena/run.py [FILE...]
    LANGARENA=../LangArena C_BINS=gcc=../LangArena/c-gcc-bench \
        python3 benchmarks/langarena/run.py

JIHOO is the compiler (default: out/jihoo, else `jihoo`), FLAGS its flags
(default: `-O2 --release`), RUNS the number of runs (default: 3). C_BINS is a
comma-separated list of `name=path` of LangArena's C benchmark binary (built
with `make prod` in its `c/` directory), run from LANGARENA's `c/` with its
`run.js`, one benchmark at a time. Each program prints
`Name: OK in 1.234s`, the format of LangArena's harness: the time of the
measured runs only, after the warmup.
"""
import os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
default = os.path.join(ROOT, "out", "jihoo")
JIHOO = os.environ.get("JIHOO", default if os.path.exists(default) else "jihoo")
FLAGS = os.environ.get("FLAGS", "-O2 --release").split()
RUNS = int(os.environ.get("RUNS", "3"))
LANGARENA = os.environ.get("LANGARENA", os.path.join(ROOT, "..", "LangArena"))
C_BINS = [b.split("=", 1) for b in os.environ.get("C_BINS", "").split(",") if b]
FILES = sys.argv[1:] or sorted(
    f[:-3] for f in os.listdir(HERE) if f.endswith(".jh") and f != "helper.jh"
)
LINE = re.compile(r"^(\S+): (OK|ERR\S*) in ([\d.]+)s", re.M)


def results(cmd, cwd=None):
    out = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd, check=True).stdout
    found = LINE.findall(out)
    for name, status, _ in found:
        if status != "OK":
            sys.exit(f"{name}: wrong checksum ({status})")
    return {name: float(t) for name, _, t in found}


def best(cmd, cwd=None):
    times = {}
    for _ in range(RUNS):
        for name, t in results(cmd, cwd).items():
            times[name] = min(t, times.get(name, t))
    return times


with tempfile.TemporaryDirectory() as tmp:
    jh = {}
    for f in FILES:
        exe = os.path.join(tmp, f)
        subprocess.run([JIHOO, "build", *FLAGS, os.path.join(HERE, f + ".jh"), "-o", exe], check=True)
        jh.update(best([exe]))
    cs = []
    for label, path in C_BINS:
        times = {}
        for name in jh:
            cdir = os.path.join(LANGARENA, "c")
            times.update(best([os.path.abspath(path), "../run.js", name], cdir))
        cs.append((label, times))
    head = f"{'benchmark':24} {'jihoo':>7}"
    for label, _ in cs:
        head += f" {label:>7}"
    for label, _ in cs:
        head += f" {'/' + label:>7}"
    print(head)
    for name, t in jh.items():
        line = f"{name:24} {t:7.3f}"
        for _, times in cs:
            line += f" {times.get(name, float('nan')):7.3f}"
        for _, times in cs:
            line += f" {t / times[name] if name in times else float('nan'):7.2f}"
        print(line)
