# Cubical proof language

This page lists the forms accepted by `jihoo prove file.jhp` and by
[proof literals](#jihoo-interfaces). Start with [Dependent types and cubical proofs](../language/cubical.md)
for a walkthrough. [The cubical kernel](../internals/cubical-kernel.md)
describes conversion and the derived operations.

## Commands and expressions

```text
file       ::= command*
command    ::= "def" name ":" expr "=" expr ";"
             | "check" expr ":" expr ";"
             | "type" expr ";"
             | "eval" expr ";"
expr       ::= primary arguments* ("->" expr)?
primary    ::= name | "0" | "1" | "?" | "(" expr ")"
arguments  ::= "(" expr ("," expr)* ")"
name       ::= [A-Za-z_][A-Za-z_0-9]*
```

ASCII whitespace and `//` line comments separate tokens. Names are
case-sensitive. Comma lists are nonempty and have no trailing comma.
Application binds more tightly than `->`. Arrows associate to the right.

| Command | Effect |
| --- | --- |
| `def f : T = t;` | Check `T` is a type and `t : T`. Bind the transparent definition `f` in later commands. |
| `check t : T;` | Check `t` at `T` without binding a name. |
| `type t;` | Infer the type of `t` and print its normal form. |
| `eval t;` | Infer the type of `t` and print the normal form of `t`. |

Definitions cannot be recursive, duplicated or named `_`. A local binder
can shadow a name. The binder `_` introduces no usable name. Primitive
forms and universe names are reserved. The derived forms `comp`, `fill`
and `pathInd` defer to a user binding of the same name.

`prove` emits one line per query in command order after checking the
whole file. On failure it reports the first error and discards all output.
Use `--error-format=json` for a [source span](command-line.md#structured-source-diagnostics).
Printed terms unfold definitions and can rename bound variables.

## Types and terms

The notation `B[t/x]` means substitution of `t` for `x`. It is used only
in the descriptions below. To apply a function in a proof, write `f(t)`.

| Form | Rule |
| --- | --- |
| `U`, `U0`, `U1`, … | `U` is `U0`. Each `Uₙ` belongs to `Uₙ₊₁`. Levels are noncumulative. A written level has one to six decimal digits. |
| `Pi(x, A, B)` | A function from `x : A` to `B`. The binder scopes only `B`. `A -> B` abbreviates `Pi(_, A, B)`. |
| `fun(x, t)` | Check against a function type. The domain comes from that type. |
| `lam(x, A, t)` | Infer a function type from the domain `A` and the inferred type of `t`. |
| `f(t, u)` | Curried application. After checking `t : A`, the first result has type `B[t/x]`. |
| `Sigma(x, A, B)` | A dependent pair. The binder scopes only `B`. |
| `pair(t, u)` | Check against a pair type. Check `t : A`, then `u : B[t/x]`. |
| `fst(p)`, `snd(p)` | Project components of types `A` and `B[fst(p)/x]`. |
| `ann(t, A)` | Check `t : A` and give the expression the inferable type `A`. |
| `?` | Fail with the local context and, if available, the expected type. |

`Pi` and `Sigma` use the maximum of the two universe levels. Conversion
uses computation, renaming and eta for functions, pairs and paths.

### Implicit arguments

Leading `implicit(x, A, B)` binders in a definition signature elaborate
to `Pi`. Bind them explicitly in the body. At a named call, group the
explicit arguments in one list so inference can see their types together.

The checker matches the checked argument types and the expected result
in signature order. It can look inside `Fin`, successor constructors,
functions, pairs, path families and path endpoints. A candidate must
have the right type or universe and remain in scope. This bounded search
can fail even if an explicit application checks.

* In `type f;` the bare definition retains its full signature.
* In `check f : T;` the expected type can supply implicit arguments.
* Use `explicit(f)(a, b, x)` to supply every argument in binder order.

A signature can ask for a whole family `F`. In `Pi(n, Nat, F(n))`
the argument of `F` is exactly the bound variable. The function below
receives `lam(k, Nat, fzero(k))`, whose result has type `Fin(succ(k))`.
The checker infers `F = lam(k, Nat, Fin(succ(k)))`.

```jhp title="at-zero.jhp"
def atZero : implicit(F, Nat -> U, Pi(n, Nat, F(n)) -> F(zero)) =
  fun(F, fun(f, f(zero)));
type atZero(lam(k, Nat, fzero(k)));
eval atZero(lam(k, Nat, fzero(k)));
```

```text
Fin(succ(zero))
fzero(zero)
```

The same pattern works for `Sigma(x, A, F(x))`. For an open family
`G`, matching `G(b)` with `G(true)` can also recover the index `b`.
Once a family computes away, use an explicit index if needed.

## Data and induction

`Bool`, `Nat` and `Fin(n)` are in `U`. The bound `n` has type `Nat`.

| Constructor | Type |
| --- | --- |
| `true`, `false` | `Bool` |
| `zero`, `succ(k)` for `k : Nat` | `Nat` |
| `fzero(k)` for `k : Nat` | `Fin(succ(k))` |
| `fsucc(j)` for `j : Fin(k)` | `Fin(succ(k))` |

`toNat(j)` forgets the bound. It sends `fzero(k)` to `zero` and
`fsucc(j)` to `succ(toNat(j))`.

`if(b, t, f)` checks both branches at one type, even for a literal
condition. It normally infers the type from `t`. If `t` needs a goal,
the enclosing type or the type of `f` can supply it. For example,
`check if(true, fun(x, x), fun(_, false)) : Bool -> Bool;` checks both
functions at `Bool -> Bool`. Use `boolInd` when the two branch types
depend on the value of the condition.

For induction, the motive `P` is an inferable function returning types
in a universe. It determines both the type of each branch and the result.

| Expression | Branch requirements | Result |
| --- | --- | --- |
| `boolInd(b, P, t, f)` | `t : P(true)` and `f : P(false)` | `P(b)` |
| `natInd(n, P, z, s)` | `z : P(zero)` and `s(k, ih) : P(succ(k))` for `ih : P(k)` | `P(n)` |
| `finInd(x, P, z, s)` | `z(k) : P(succ(k), fzero(k))` and `s(k, j, ih) : P(succ(k), fsucc(j))` | `P(n, x)` for `x : Fin(n)` |

In the finite step `j : Fin(k)` and `ih : P(k, j)`. Both recursive
eliminators supply the induction hypothesis only at the predecessor.

## Dimensions and paths

Dimensions have a separate sort. The literals `0` and `1` are interval
endpoints. Use `zero` and `succ(zero)` for natural numbers.

| Dimension | Operation |
| --- | --- |
| `rev(i)` | Reverse the interval. |
| `meet(i, j)` | Meet, with `0` absorbing and `1` neutral. |
| `join(i, j)` | Join, with `1` absorbing and `0` neutral. |

These form a free De Morgan algebra. In particular, `meet(i, rev(i))`
can differ from `0` even though its face at `1` is empty.

| Form | Rule |
| --- | --- |
| `PathP(i, A, a, b)` | The binder scopes `A`. Check `a : A[0/i]` and `b : A[1/i]`. The path type lives at the level of `A`. |
| `Path(A, a, b)` | A path in a constant type. |
| `path(i, t)` | Check the line in the expected family and verify both endpoints. |
| `at(p, r)` | Evaluate a path at dimension `r`. The result has type `A[r/i]`. |
| `transport(i, A, x)` | Move `x : A[0/i]` to `A[1/i]`. Only `A` can use the binder. |

The following operations use a path in a constant type `A`.

* `refl` needs a path goal whose endpoints agree by conversion.
* `simp` or `simp(p, q, ...)` uses checked hints in the goal's carrier,
  in either direction. It can lift steps through `succ` for naturals.
* For `p : Path(A, a, b)`, `rewrite(p, P, z)` moves `z : P(a)` to `P(b)`.
* `pathInd(p, P, z)` checks `P : Pi(y, A, Path(A, a, y) -> U)` at any
  universe level. It moves `z : P(a, refl)` to `P(b, p)`.

For example, the following motive remembers both the endpoint and the path
in a pair. The starting pair is `(true, refl)`.

```jhp title="based.jhp"
def Based : U = Sigma(b, Bool, Path(Bool, true, b));
def start : Based = pair(true, refl);
def P : Pi(b, Bool, Path(Bool, true, b) -> U) =
  fun(b, fun(p, Path(Based, start, pair(b, p))));
def contract : Pi(b, Bool, Pi(p, Path(Bool, true, b), P(b, p))) =
  fun(b, fun(p, pathInd(p, P, refl)));
check refl : Path(P(true, refl), contract(true, refl), refl);
```

## Composition and filling

A tube `face(r, j, u)` gives a value `u` along a fresh dimension `j`
where `r = 1`. The name `j` scopes only `u`. In the table, `…` stands
for zero or more additional tubes.

| Form | Tubes | Result |
| --- | --- | --- |
| `hcomp(A, b, face(r, j, u), …)` | 1–16 | A value in the fixed type `A`. |
| `comp(i, A, b, …)` | 0–16 | A value in `A[1/i]`. With no tubes this is transport. |
| `fill(i, A, b, …)` | 0–16 | A path in `A` from `b` to the corresponding composition. |

The binder `i` scopes only the family `A`. The base has type `A[0/i]`.
Each tube has type `A[j/i]` on its face, equals the base at `j = 0`
there and agrees with every other tube on their overlap. When a face is
active, composition returns that tube at `1` and filling follows the tube.

A face can justify the **final type comparison** for an independently
inferred term. Introductions such as `fun` still need a usable expected
type in the full context. Give an explicit `ann` when necessary. Empty
faces still require well-typed bodies. The same rules apply to equivalences
and values on Glue faces.

## Equivalence and Glue

For `f : A -> B`, the fiber over `y` is `Sigma(x, A, Path(B, f(x), y))`.
An equivalence pairs `f` with a function giving each fiber a center and
a path from that center to each point. Both types share a universe.

| Form | Rule |
| --- | --- |
| `Equiv(A, B)` | Type of equivalences, in the same universe as `A` and `B`. |
| `Glue(B, face(r, A, e), …)` | Attach 1–16 types to `B` using `e : Equiv(A, B)`. On overlaps both types and equivalences must agree. |
| `glue(G, b, a, …)` | For a visible Glue system `G`, supply the base `b` and one value per face in order. Each must map to `b` on its face. Values must agree on overlaps. |
| `unglue(G, x)` | Map `x : G` into the base type. |
| `V(r, A, B, e)` | Abbreviation for `Glue(B, face(rev(r), A, e))`. |
| `ua(A, B, e)` | The path `path(i, V(i, A, B, e))` from `A` to `B` in their universe. |

An active face selects its attached type and value. If all faces are
empty the base remains. Transport along `ua` applies the forward map,
and the reverse direction uses the chosen centers.

## Jihoo interfaces

Each [builtin](builtins.md#cubical-proofs) joins one or more string literals
with newlines and checks them in a fresh environment.

| Call | Result |
| --- | --- |
| `cubical_check("…")` | Unit after successful checking. Query output is discarded. |
| `cubical_eval("…")` | A single concrete `Bool` or `Nat` becomes a `bool` or `i64`. |
| `fin_at(xs, "…")` | A concrete `Fin(N)` selects a Plain element of the fixed array `[T; N]`. |

Both scalar builtins require exactly one `eval`. Additional `type` queries
are checked and ignored. The compiler validates the finite bound and the
numeric index before lowering the access. Errors in literals point back
to their original spelling, including escapes.

For dynamic source, `import jihoo.cubical` and pass a `str` to one of
the following functions. Each returns `Result(T, cubical.Error)`.

| Function | Success type `T` |
| --- | --- |
| `cubical.prove(source)` | `String` containing all query lines, each ending in a newline |
| `cubical.queries(source)` | `Vec(cubical.Query)` with one entry per `type` or `eval` in source order |
| `cubical.scalar(source)` | `cubical.Scalar`, one of `Boolean(bool)`, `Natural(i64)` or `Index(i64, i64)` with index first and bound second |
| `cubical.scalar_at(source)` | `(cubical.Scalar, i64)` with the byte offset of the evaluated expression |

A query carries `kind` (`QueryKind.Type` or `QueryKind.Eval`), a `text`
result without the newline, and two byte offsets. The slice
`source[query.start..query.end]` covers the expression, including grouping
parentheses and excluding the command word, trailing comments and semicolon.

An error contains `offset: i64` and `message: String`. Offsets are
zero-based byte positions in the supplied source. An error at end of
input can have offset `source.len`.

## Limits

| Resource | Current bound |
| --- | --- |
| Parsed expressions | 100,000 nodes, nesting and tree height up to 128 |
| Dimension normal form | 64 clauses, 64 literals per clause, 8,192 distributed products per operation |
| Core arena | 300,000 slots, depth 512 and 4,000,000 charged steps |
| Implicit matching | Recursive descent through depth 64 |
| Simplification | 32 hints, 128 search entries and 16 successor lifts per step |
| Printing | Depth 256, 65,536 bytes per result and 1,048,576 bytes for all output including newlines |

Exhaustion rejects the proof. A diagnostic may abbreviate a term with
`...`. A successful query always prints its complete result.
