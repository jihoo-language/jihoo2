#!/usr/bin/env python3
"""Verify checked indexing and unchecked branded projection in unoptimized dumps."""

import argparse
import re
import subprocess
from pathlib import Path


def function(text, heading):
    match = re.search(rf"^{heading}[^\n]*\{{\n(.*?)^\}}", text, re.MULTILINE | re.DOTALL)
    if match is None:
        raise AssertionError(f"missing function matching {heading}")
    return match[1]


def lookup(mir, llvm, name, projections, calls, mutable=False):
    body = function(mir, rf"fn {name}\(")
    ir = function(llvm, rf'define [^\n]*@"main\.{name}_')
    borrow = r"&mut " if mutable else r"&"
    assert len(re.findall(rf"{borrow}\(\*_\d+\)\.WorldElem\(_\d+\)", body)) == projections, body
    assert len(re.findall(r"\bcall ", body)) == calls, body
    assert not re.search(r"\b(assert|switch)\b|panic|WorldBuffer", body), body

    assert len(re.findall(r"\bzext i32 .+ to i64", ir)) == projections, ir
    assert len(re.findall(r"\bmul i64\b", ir)) == projections, ir
    assert len(re.findall(r"getelementptr .* i64 %", ir)) == projections, ir
    assert len(re.findall(r"\bcall\b", ir)) == calls, ir
    assert not re.search(r"\b(icmp|fcmp|load i64|br i1)\b|panic|llvm\.assume", ir), ir
    if calls:
        assert re.search(r"call .*std\.vec\.Vec_WorldId_.*\.index\.", ir), ir
        assert re.search(r"call [^\n]+\n(?:[^\n]+\n)*?\s*%\w+ = load i32", ir), ir


def checked_index(mir, llvm, element_mir, element_llvm):
    body = function(mir, rf"fn Vec\({element_mir}\)\.index ")
    ir = function(llvm, rf'define [^\n]*@"std\.vec\.Vec_{element_llvm}\.index\.')
    assert "switch " in body and 'index out of bounds' in body, body
    assert "load i64" in ir and "icmp uge i64" in ir and "br i1" in ir and "panic" in ir, ir


def verify(compiler, release):
    source = Path(__file__).resolve().parent.parent / "tests/run/worlds_mir.jh"
    flags = ["-O0", *(["--release"] if release else [])]
    mir = subprocess.check_output([compiler, "emit-mir", *flags, source], text=True)
    llvm = subprocess.check_output([compiler, "emit-llvm", *flags, source], text=True)

    lookup(mir, llvm, "read_world", 1, 0)
    lookup(mir, llvm, "write_world", 1, 0, mutable=True)
    lookup(mir, llvm, "read_edge", 2, 1)
    ordinary = function(mir, r"fn Arena\(i64\)\.index ")
    ordinary_ir = function(llvm, r'define [^\n]*@"std\.arena\.Arena_i64_\.index\.')
    assert "call Vec(i64).index(" in ordinary, ordinary
    assert re.search(r'call ptr @"std\.vec\.Vec_i64_\.index\.', ordinary_ir), ordinary_ir
    checked_index(mir, llvm, r"WorldId\(\d+\)", r"WorldId_\d+__")
    checked_index(mir, llvm, "i64", "i64_")
    mode = "--release" if release else "debug"
    print(f"{mode} -O0 MIR and LLVM IR passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", nargs="?", default="out/dev-jihoo")
    args = parser.parse_args()
    for release in (False, True):
        verify(args.compiler, release)


if __name__ == "__main__":
    main()
