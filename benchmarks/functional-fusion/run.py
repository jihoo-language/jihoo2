#!/usr/bin/env python3
"""Check and measure function composition with Jihoo and a C compiler.

Use --llvm with the compatibility compiler for optimized LLVM IR checks.
The default path uses tinyasm objects, cc and GNU binutils.
"""
import argparse
import json
import os
import platform
from pathlib import Path
import re
import statistics
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
NAMES = ["functional", "staged", "iterator", "eager", "handwritten", "c"]
EXTRA = ("iterator_take", "iterator_zip", "iterator_returned")
COMPOSED = ("functional", "staged", "iterator", *EXTRA)


def run(command, **env):
    result = subprocess.run([str(x) for x in command], cwd=ROOT,
                            env=dict(os.environ, LC_ALL="C", **env),
                            capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(f"Command failed: {command}\n{result.stdout}{result.stderr}")
    return result.stdout


def inspect_ir(path):
    source = path.read_text()
    definitions = dict(re.findall(
        r"^define [^\n]*@([\w.$]+)\([^\n]*\)[^\n]*\{\n(.*?)^\}",
        source, re.M | re.S))
    results = {}
    for entry in [*NAMES[:-1], *EXTRA]:
        visited, pending, external, indirect = set(), [entry], set(), []
        while pending:
            name = pending.pop()
            if name in visited:
                continue
            if name not in definitions:
                raise RuntimeError(f"missing IR definition: {name}")
            visited.add(name)
            for line in definitions[name].splitlines():
                if not re.search(r"\b(?:call|invoke)\b", line):
                    continue
                target = re.search(r"@([\w.$]+)\(", line)
                if not target:
                    indirect.append(line.strip())
                elif target[1] in definitions:
                    pending.append(target[1])
                elif not target[1].startswith("llvm."):
                    external.add(target[1])
        results[entry] = {"reachable_functions": sorted(visited),
                          "external_calls": sorted(external),
                          "indirect_calls": indirect}
    # The experiment succeeds structurally only if the compositions have
    # no runtime callback calls and no external calls (including allocation).
    for name in COMPOSED:
        if results[name]["external_calls"] or results[name]["indirect_calls"]:
            raise RuntimeError(f"composition did not fuse completely: {results[name]}")
    return results


def inspect_native(obj):
    """Follow .text relocations, including addresses of closures, from each kernel."""
    symbols = {}
    undefined = set()
    for line in run(["nm", "-S", "-P", obj]).splitlines():
        name, kind, *fields = line.split()
        if kind in ("T", "t"):
            symbols[name] = tuple(int(n, 16) for n in fields)
        elif kind == "U":
            undefined.add(name)
    _, section, relocations = run(["readelf", "-Wr", obj]).partition("Relocation section '.rela.text'")
    if not section:
        raise RuntimeError(f"expected .rela.text relocations in {obj}")
    edges = [(int(address, 16), symbol) for address, symbol in re.findall(
        r"^([0-9a-f]+)\s+\w+\s+R_\w+\s+\w+\s+([\w.$]+)", relocations.split("\n\n")[0], re.M)]
    results = {}
    for entry in [*NAMES[:-1], *EXTRA]:
        pending, visited, external = [entry], set(), set()
        while pending:
            name = pending.pop()
            if name in visited:
                continue
            visited.add(name)
            start, length = symbols[name]
            for offset, target in edges:
                if start <= offset < start + length:
                    if target in symbols:
                        pending.append(target)
                    elif target in undefined:
                        external.add(target)
        if entry in COMPOSED and external:
            raise RuntimeError(f"{entry} reaches external symbols: {sorted(external)}")
        results[entry] = {"reachable_functions": sorted(visited), "external_symbols": sorted(external)}
    if "free" not in results["eager"]["external_symbols"]:
        raise RuntimeError("missing allocator relocation in the eager control")
    return results


def inspect_machine_code(obj, output, prefix):
    section = output / "text.bin"
    run([prefix + "objcopy", "--dump-section", f".text={section}", obj])
    text = section.read_bytes()
    bodies = {}
    for line in run([prefix + "nm", "--defined-only", "--print-size", "--format=posix", obj]).splitlines():
        name, kind, *fields = line.split()
        if name in ("functional", "staged", "iterator", "handwritten") and kind == "T":
            start, length = (int(n, 16) for n in fields)
            bodies[name] = text[start:start + length]
    return {"bytes": {name: len(body) for name, body in bodies.items()},
            "functional_equals_staged": bodies["functional"] == bodies["staged"],
            "iterator_equals_handwritten": bodies["iterator"] == bodies["handwritten"],
            "functional_equals_handwritten": bodies["functional"] == bodies["handwritten"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--llvm", action="store_true", help="use the optional compiler, clang and opt")
    parser.add_argument("--compiler", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT / "out/functional-fusion/results")
    parser.add_argument("--size", type=int, default=1_000_000)
    parser.add_argument("--iterations", type=int, default=64)
    parser.add_argument("--repeats", type=int, default=7)
    parser.add_argument("--check-only", action="store_true",
                        help="check correctness, allocations and code generation without timing samples")
    parser.add_argument("--max-iterator-over-c", type=float,
                        help="optionally fail when the iterator/C median ratio exceeds this value")
    args = parser.parse_args()
    if min(args.size, args.iterations, args.repeats) < 1:
        parser.error("size, iterations and repeats must be positive")
    if args.max_iterator_over_c is not None and args.max_iterator_over_c <= 0:
        parser.error("max-iterator-over-c must be positive")
    if args.check_only and args.max_iterator_over_c is not None:
        parser.error("--max-iterator-over-c requires timing; omit --check-only")
    default = "out/jihoo-compat" if args.llvm else "out/jihoo"
    compiler, output = (args.compiler or ROOT / default).resolve(), args.output.resolve()
    cc = "clang" if args.llvm else os.environ.get("CC", "cc")
    prefix = "llvm-" if args.llvm else ""
    output.mkdir(parents=True, exist_ok=True)
    report = {"host": platform.platform(), "compiler": str(compiler),
              "backend": "llvm" if args.llvm else "tinyasm",
              "cc": run([cc, "--version"]).splitlines()[0],
              "size": args.size, "iterations": args.iterations,
              "repeats": args.repeats, "timing_measured": not args.check_only,
              "validation": {}, "allocations": {}}
    reference = output / "reference.o"
    if args.llvm:
        report.update(clang=report["cc"], opt=run(["opt", "--version"]).strip())
        run([cc, "-O2", "-fwrapv", "-S", "-emit-llvm", HERE / "reference.c",
             "-o", output / "reference.raw.ll"])
        run(["opt", "-passes=default<O2>", "-S", output / "reference.raw.ll",
             "-o", output / "reference.ll"])
        run([cc, "-O2", "-c", output / "reference.ll", "-o", reference])
    else:
        run([cc, "-O2", "-fwrapv", "-c", HERE / "reference.c", "-o", reference])
    for wrapping in (False, True):
        for level in (0, 2):
            label = f"{'wrapping' if wrapping else 'checked'}-O{level}"
            raw, optimized = output / f"{label}.raw.ll", output / f"{label}.ll"
            obj, exe = output / f"{label}.o", output / label
            start = time.perf_counter()
            flags = ["--lib", *(["--release"] if wrapping else []), HERE / "kernels.jh"]
            if args.llvm:
                run([compiler, "emit-llvm", *flags, "-o", raw], JIHOO_BACKEND="llvm")
                run(["opt", f"-passes=default<O{level}>", "-S", raw, "-o", optimized])
                run([cc, f"-O{level}", "-c", optimized, "-o", obj])
            else:
                run([compiler, "emit-obj", f"-O{level}", *flags, "-o", obj], JIHOO_BACKEND="tinyasm")
            # fwrapv matches jihoo release arithmetic; checked validation uses
            # bounded values. No LTO: the harness cannot hoist kernel calls.
            run([cc, "-O2", "-fwrapv", "-Wall", "-Wextra", "-Werror",
                 HERE / "harness.c", reference, obj,
                 "-Wl,--wrap=malloc,--wrap=realloc,--wrap=free", "-o", exe])
            validation = run([exe, "check", int(wrapping)]).strip()
            report["validation"][label] = validation
            report["allocations"][label] = json.loads(run([exe, "check-allocations"]))
            print(f"{label}: {validation}", flush=True)
            if wrapping and level == 2:
                report["build_seconds"] = time.perf_counter() - start
                if args.llvm:
                    report["ir"] = inspect_ir(optimized)
                else:
                    report["relocations"] = inspect_native(obj)
                report["machine_code"] = inspect_machine_code(obj, output, prefix)
                print(f"Machine code: {report['machine_code']}", flush=True)
                (output / "kernels.asm").write_text(run([prefix + "objdump", "-d", obj]))
                benchmark = exe
    if args.check_only:
        (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        print(f"Correctness, allocations and code checks passed. Artifacts in {output}", flush=True)
        return
    samples = {name: [] for name in NAMES}
    metadata = {}
    expected = None
    for repetition in range(args.repeats + 1):
        # Rotate order; the first round warms every implementation.
        order = NAMES[repetition % len(NAMES):] + NAMES[:repetition % len(NAMES)]
        for name in order:
            sample = json.loads(run([benchmark, name, args.size, args.iterations]))
            observed = sample["sample"], sample["checksum"]
            if expected is None:
                expected = observed
            if observed != expected:
                raise RuntimeError(f"benchmark result mismatch: {name}: {observed} != {expected}")
            metadata[name] = {k: v for k, v in sample.items() if k != "seconds"}
            if repetition:
                samples[name].append(sample["seconds"])
    reference = statistics.median(samples["c"])
    report["results"] = {}
    for name in NAMES:
        median = statistics.median(samples[name])
        report["results"][name] = {**metadata[name], "seconds": median,
                                    "over_c": median / reference, "samples": samples[name]}
        print(f"{name:12} {median:.6f}s  C ratio={median/reference:.3f}  "
              f"allocations/call={metadata[name]['allocations']}", flush=True)
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"Artifacts: {output}")
    if (args.max_iterator_over_c is not None and
            report["results"]["iterator"]["over_c"] > args.max_iterator_over_c):
        raise SystemExit("iterator runtime exceeded the requested C ratio; see report.json")


if __name__ == "__main__":
    main()
