#!/usr/bin/env python3
"""Check the Jihoo kernel, replay its witnesses in Lean and audit the results."""

import argparse
from itertools import product
import os
from pathlib import Path
import shutil
import subprocess

from reflect import app, cell_access, ident, parse, reflect

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BUILD = ROOT / "out/fvdd/generated"
VERSION = (HERE / "lean-toolchain").read_text().strip().split(":v")[1]
# Jihoo source, generated Lean module and its immediate import.
MODULES = (
    ("kernel", "Kernel", None),
    ("nat", "NatTheory", "Kernel"),
    ("claims", "Claims", "NatTheory"),
)


def term(data):
    """Accept only constructor trees with unsigned literal payloads."""
    match data:
        case str(n) if n.isdecimal() and int(n) < 2**64:
            return str(int(n))
        case [str(name), *args] if name[0].isupper() and args:
            return app("." + ident(name), [term(a) for a in args])
    raise ValueError(f"invalid witness subtree {data!r}")


def witnesses(compiler):
    dump = subprocess.check_output(
        [compiler, "run", "-I", "compiler", "proofs/witnesses.jh"], text=True
    )
    params = "(sx sy product credit : Bool)"
    selection = "match sx, sy, product, credit with"
    terms = [f"def witness {params} : Term := {selection}"]
    verdicts = [f"def observed {params} : Bool := {selection}"]
    bits = ("false", "true")
    cell, *rows = dump.splitlines()
    rectangular = "def cellWitness : Term := " + term(parse(cell))
    for key, line in zip(product(bits, repeat=4), rows, strict=True):
        *inputs, result, proof = line.split(" ", 5)
        if tuple(inputs) != key or result not in bits:
            raise ValueError(f"unexpected proof table row for {key}")
        arm = "  | " + ", ".join(key) + " => "
        terms.append(arm + term(parse(proof)))
        verdicts.append(arm + result)
    return "\n".join(["import Claims", "namespace FVDD", rectangular, *terms, *verdicts, "end FVDD", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, help="use an existing Jihoo compiler instead of ./dev")
    parser.add_argument("--lake", type=Path, help="use Lake from this Lean distribution")
    args = parser.parse_args()
    compiler = args.compiler.absolute() if args.compiler else ROOT / "out/dev-jihoo"
    local = ROOT / f"out/fvdd-tools/lean-{VERSION}-linux/bin/lake"
    lake = args.lake.absolute() if args.lake else (local if local.is_file() else shutil.which("lake"))
    if not lake:
        parser.error(f"Lean {VERSION} required, see docs/internals/fvdd.md")
    actual = subprocess.check_output([lake, "--version"], cwd=HERE, text=True).strip()
    if f"(Lean version {VERSION})" not in actual:
        parser.error(f"expected Lean {VERSION}, found {actual}")
    os.chdir(ROOT)
    if not args.compiler:
        subprocess.run(["./dev"], check=True)
    subprocess.run([compiler, "test", "compiler/extent.jh"], check=True)
    # A platform-specific module could otherwise shadow a reflected source.
    files = {str(ROOT / f"compiler/fvdd/{source}.jh") for source, _, _ in MODULES}
    for inputs in (["--tests", "compiler/extent.jh"], ["-I", "compiler", "proofs/witnesses.jh"]):
        deps = subprocess.check_output([compiler, "deps", *inputs], text=True).splitlines()
        if missing := files.difference(deps):
            raise SystemExit(f"reflected files missing from {inputs[-1]} dependencies: {sorted(missing)}")
    BUILD.mkdir(parents=True, exist_ok=True)

    def generate(name, code):
        path = BUILD / (name + ".lean")
        if not path.exists() or path.read_text() != code:
            path.write_text(code)

    for source, name, dependency in MODULES:
        code = reflect(compiler, f"compiler/fvdd/{source}.jh")
        generate(name, (f"import {dependency}\n" if dependency else "") + code)
    generate("CellAccess", cell_access(compiler))
    generate("Witnesses", witnesses(compiler))
    subprocess.run([lake, "build"], cwd=HERE, check=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode) from error
    except ValueError as error:
        raise SystemExit(str(error)) from error
