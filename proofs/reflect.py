"""Reflect the pure, first-order fragment used by the checker from jihoo emit-ast.

Boxes, dereferences and clones denote immutable values. Only immutable let
bindings and unguarded matches are supported. Unknown forms fail the build.
"""

import re
import subprocess


def parse(dump):
    stack = [("", [])]
    for token in re.findall(r"[()\[\]]|[^()\[\]\s]+", dump):
        if token in ("(", "["):
            stack.append((")" if token == "(" else "]", []))
        elif token in (")", "]"):
            close, fields = stack.pop()
            if close != token:
                raise ValueError("unbalanced AST")
            stack[-1][1].append(fields)
        else:
            stack[-1][1].append(token)
    if len(stack) != 1 or len(stack[0][1]) != 1:
        raise ValueError("expected one AST")
    return stack[0][1][0]


def ident(name):
    if not re.fullmatch("[a-zA-Z_][a-zA-Z_0-9]*", name):
        raise ValueError(f"invalid identifier {name!r}")
    return {"u64": "UInt64", "bool": "Bool", "Some": "some", "None": "none"}.get(name, name)


def ty(node):
    match node:
        case ["path", _, [name], "_"]:
            return ident(name)
        case ["path", _, ["Box"], [["name", _, arg]]]:
            return ident(arg)
        case ["path", _, ["Option"], [["name", _, arg]]]:
            return f"(Option {ident(arg)})"
    raise ValueError(f"unsupported type {node}")


def app(fn, args):
    return "(" + " ".join([fn, *args]) + ")" if args else fn


def pattern(node):
    match node:
        case ["wild", _]:
            return "_"
        case ["variant", _, [name], args]:
            return app("." + ident(name), [pattern(a) for a in args])
        case ["name", _, name, "let"]:
            return ("." if name[0].isupper() else "") + ident(name)
    raise ValueError(f"unsupported pattern {node}")


def arm(node):
    match node:
        case ["arm", _, pat, "_", body]:
            return f"| {pattern(pat)} => {expr(body)}"
    raise ValueError(f"unsupported arm {node}")


def binding(node):
    match node:
        case ["let", _, "let", ["name", _, name, "let"], "_", value]:
            return f"let {ident(name)} := {expr(value)}; "
    raise ValueError(f"unsupported binding {node}")


def expr(node):
    match node:
        case ["name", _, name]:
            return ident(name)
        case ["bool", _, ("true" | "false") as b]:
            return b
        case ["int", _, n] if n.isdecimal() and int(n) < 2**64:
            return str(int(n))
        case ["block", _, [], body] | ["do", _, body]:
            return expr(body)
        case ["block", _, bindings, body]:
            return "(" + "".join(map(binding, bindings)) + expr(body) + ")"
        case ["field", _, ["name", _, "kernel"], "check"]:
            return "check"
        case ["field", _, ["name", _, "nat"], fn] if fn in {
            "plus", "times", "le", "pi", "implies", "proves"
        }:
            return fn
        case ["call", _, ["field", _, ["name", _, "Box"], "new"], [arg]]:
            return expr(arg)
        case ["call", _, ["field", _, arg, "deref" | "clone"], []]:
            return expr(arg)
        case ["field", _, ["name", _, ("Expr" | "Ty" | "Ctx" | "Term") as kind], name]:
            return f"{kind}.{ident(name)}"
        case ["call", _, fn, args]:
            return app(expr(fn), [expr(a) for a in args])
        case ["binary", _, ("==" | "!=" | "<=") as op, a, b]:
            rel = {"==": "=", "!=": "≠", "<=": "≤"}[op]
            return f"(decide ({expr(a)} {rel} {expr(b)}))"
        case ["binary", _, "+%", a, b]:
            return f"(({expr(a)} : UInt64) + {expr(b)})"
        case ["binary", _, ("&&" | "||") as op, a, b]:
            return f"({expr(a)} {op} {expr(b)})"
        case ["if", _, test, yes, no]:
            return f"(if {expr(test)} then {expr(yes)} else {expr(no)})"
        case ["match", _, e, arms]:
            return f"(match {expr(e)} with " + " ".join(map(arm, arms)) + ")"
    raise ValueError(f"unsupported expression {node}")


def param(node):
    match node:
        case ["param", _, name, "let", t, []]:
            return f"({ident(name)} : {ty(t)})"
    raise ValueError(f"unsupported parameter {node}")


def variant(node):
    match node:
        case ["variant", _, name, args]:
            return "  | " + ident(name) + "".join(f" (_ : {ty(a)})" for a in args)
    raise ValueError(f"unsupported variant {node}")


def item(node):
    match node:
        case ["item", _, "priv", [], ["import", ["kernel" | "nat"], "_"]]:
            return ""
        case ["item", _, _, [], ["type", a, ["path", _, ["kernel" | "nat", b], "_"]]] if a == b:
            return ""
        case ["item", _, _, attrs, ["enum", name, [], constructors]]:
            match attrs:
                case [] | [["attr", _, "derive", [["arg", _, "Clone"]]]]:
                    deriving = ""
                case [["attr", _, "derive", [["arg", _, "Clone"], ["arg", _, "Eq"]]]]:
                    deriving = "\n  deriving DecidableEq"
                case _:
                    raise ValueError(f"unsupported attributes {attrs}")
            return f"inductive {ident(name)} where\n" + "\n".join(map(variant, constructors)) + deriving
        case ["item", _, _, [], ["fn", name, _, "normal", "safe", "fixed", args, "value", t, body]]:
            params = " ".join(map(param, args))
            return f"def {ident(name)} {params} : {ty(t)} :=\n  {expr(body)}"
    raise ValueError(f"unsupported declaration {node}")


def module_items(compiler, path):
    dump = subprocess.check_output([compiler, "emit-ast", path], text=True)
    match parse(dump):
        case ["module", [], *items]:
            return items
    raise ValueError(f"unsupported module {path}")


def reflect(compiler, path):
    definitions = filter(None, map(item, module_items(compiler, path)))
    header = "set_option autoImplicit false\nnamespace FVDD\n\n"
    return header + "\n\n".join(definitions) + "\n\nend FVDD\n"


def cell_expr(node):
    """Arithmetic in std.extent.cell. Preserve the width of each operation."""
    match node:
        case ["name", _, ("rows" | "cols" | "i" | "j") as x]:
            return "u64", x
        case ["cast", _, source, ["path", _, ["u128"], "_"]]:
            match source:
                case ["field", _, ["name", _, "xs"], "len"]:
                    return "u128", "(len % 2^128)"
            kind, x = cell_expr(source)
            if kind == "u64":
                return "u128", f"({x}).toNat"
        case ["binary", _, op, a, b]:
            kind, x = cell_expr(a)
            other, y = cell_expr(b)
            if kind == other:
                if op == "&&" and kind == "prop":
                    return "prop", f"({x} ∧ {y})"
                if op in ("==", "<") and kind in ("u64", "u128"):
                    rel = "=" if op == "==" else "<"
                    return "prop", f"({x} {rel} {y})"
                if op in ("*%", "+%") and kind in ("u64", "u128"):
                    value = f"({x} {op[0]} {y})"
                    return kind, value if kind == "u64" else f"({value} % 2^128)"
    raise ValueError(f"unsupported cell expression {node}")


def cell_body(decl):
    """Require a plain slice and exactly the four named u64 inputs."""
    match decl:
        case ["item", _, "pub", [["attr", _, "no_panic", []]], [
            "fn", "cell", _, "normal", "safe", "fixed", [
                ["param", _, "T", "comptime", ["path", _, ["Plain"], "_"], []],
                ["param", _, "xs", "let", ["slice", _, ["path", _, ["T"], "_"]], []],
                *args
            ], "value", ["path", _, ["Option"], [["name", _, "T"]]], body
        ]]:
            if [param(a) for a in args] == [f"({n} : UInt64)" for n in ("rows", "cols", "i", "j")]:
                return body
    raise ValueError("unsupported std.extent.cell signature")


def cell_access(compiler):
    """Project Some(extent_at(xs, pos)) to the offset, retaining the guard."""
    items = module_items(compiler, "lib/std/extent.jh")
    cell, = [decl for decl in items if decl[4][:2] == ["fn", "cell"]]
    match cell_body(cell):
        case ["block", _, [], ["if", _, test,
            ["block", _, [], ["call", _, ["name", _, "Some"], [
                ["call", _, ["name", _, "extent_at"], [["name", _, "xs"], pos]]
            ]]],
            ["do", _, ["block", _, [], ["name", _, "None"]]]
        ]]:
            predicate, guard = cell_expr(test)
            kind, index = cell_expr(pos)
            if predicate == "prop" and kind == "u64":
                return (
                    "namespace FVDD\n"
                    "def cellAccess (len : Nat) (rows cols i j : UInt64) : Option UInt64 :=\n"
                    f"  if {guard} then some {index} else none\nend FVDD\n"
                )
    raise ValueError("unsupported std.extent.cell, update its projection and proof together")
