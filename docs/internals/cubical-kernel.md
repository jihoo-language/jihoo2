# The cubical kernel

`jihoo prove` and proof literals share a checker written in Jihoo.
The checker constructs typed terms, computes with them and compares them
in context. Its input language is separate from ordinary Jihoo source.

[Writing a proof](../language/cubical.md) ·
[Proof language reference](../reference/cubical-proofs.md) ·
[Tests](#testing-a-change)

## Where a proof goes

```text
                         .jhp file        Jihoo literals
                              │                  │
                              └────────┬─────────┘
                                       ▼
                               read commands
                                       │
                       check types and build terms
                                       ↕
                        reduce and compare terms
                                       │
                          ┌────────────┴───────────┐
                          ▼                        ▼
                    query output          unit or a scalar
```

| Module | Responsibility |
| --- | --- |
| [reader.jh](../../lib/jihoo/cubical/reader.jh) | Parse commands and expressions, retaining byte offsets. |
| [cubical.jh](../../lib/jihoo/cubical.jh) | Check types, elaborate syntax, infer arguments and validate extracted constructors. |
| [core.jh](../../lib/jihoo/cubical/core.jh) | Own the term arena, substitution, conversion and computation rules. |
| [interval.jh](../../lib/jihoo/cubical/interval.jh) | Normalize dimensions and interpret their faces. |
| [kan.jh](../../lib/jihoo/cubical/kan.jh) | Derive composition and filling, including structural rules for boxes. |
| [tactic.jh](../../lib/jihoo/cubical/tactic.jh) | Search for chains of path hints. |
| [print.jh](../../lib/jihoo/cubical/print.jh) | Render terms, goals and normal forms with a bounded output buffer. |

## What must be trusted

The checker uses two judgments. Inference produces a term together with
its type. Checking consumes an expected type and returns a term. A type
annotation itself has to infer a universe. The checker verifies a whole
definition before inserting it into the global environment.

The reader and printer never choose whether two terms are equal. The
checker, core and derived operations do matter to that decision. There is
no independent pass that infers types again for every generated node.
A rule constructing a line, for example, must establish both endpoint
equations before recording them. No formal soundness or canonicity result
is claimed for this implementation.

### Inference and proof search

An implicit argument becomes an ordinary application. The checker solves
the leading binders in signature order using checked argument types and,
when available, the expected result type. A candidate inside a dependent
body must be free of the binder it would escape. The checker also checks
the candidate's type or universe. It substitutes earlier arguments into
later domains only after checking them.

For the pattern `Pi(x, A, F(x))`, the actual type `Pi(y, B, C)`
supplies the candidate `lam(y, B, C)`. The checker compares its whole
type, including the universe of `C`, with the declared type of `F`.
The abstraction binds `y` only. A candidate depending on another binder
that it would escape still fails. The same rule applies to `Sigma`.
When matching two neutral applications, the checked type of the head
supplies the argument type. Matching the indices requires equal heads.

Substitution can produce types with no source annotation. For example,
if `p : Sigma(A, U, A)`, then `snd(p)` has type `fst(p)`. To infer the
implicit type in `id(snd(p))`, follow the projection to the checked
declaration of `p` and recover the universe of `fst(p)`. The same method
works for applications of an open family and evaluations of a variable
path. An unknown universe leaves the implicit argument unsolved.

A nested call can need an expected result before it can resolve its own
arguments. The checker retains the partially prepared argument tree in
that case. It can resume checking when the outer call supplies a goal.

`simp` searches a graph of endpoints modulo conversion. Each edge names
a checked hint, a direction and a number of successor constructors. The
checker verifies the indices and bounds, applies each path at a fresh
dimension and checks the connecting endpoints. It uses the first line
directly and appends subsequent lines by transport. A zero-step plan
requires convertible endpoints.

### Crossing into Jihoo

`cubical.queries` buffers normal forms and expression ranges until every
command succeeds. `cubical.prove` joins the results with newlines. The
[language server](../reference/command-line.md#language-server) uses
the ranges to display inlay hints and invalidates them on each edit.
`cubical.scalar_at` requests exactly one evaluation and returns its source
offset along with a closed Boolean, natural or finite index. A stuck
computation cannot produce a scalar. The [compiler](../../compiler/builtins.jh) maps proof byte offsets
back into the literals, including their escape sequences.

For `fin_at`, [the compiler](../../compiler/body.jh) checks the extracted
bound against the fixed array length, tests the numeric index against that
length and requires a Plain element type. Ordinary ownership checking sees
the resulting projection and copy. This interface gives no permission to
change a borrow, a layout or the length of a dynamic slice. The
[FVDD checker](fvdd.md) for extent tests has its own terms and proofs.

## Terms, sharing and substitution

The arena is append-only. IDs identify nodes within a single proof run.
Two equal node records share an ID. Variables use fresh IDs, so renaming
a source binder has no effect on conversion. Name hints live in the
checker and are consulted only for display.

| Node | `a` | `b` | `c` | `d` |
| --- | --- | --- | --- | --- |
| `Pi`, `Sigma`, `Lam` | binder | body | domain | — |
| `Path`, `Line` | dimension | family or body | start | end |
| `At` | path | coordinate | start | end |
| `Transport` | dimension | family | value | — |
| `HComp` | type | base | tubes | — |
| `Tube` | dimension | body | face | next |

For a binder node **only field `b` is in scope**. A substitution still
visits the domain, endpoints, face and next tube even if the binder
shadows the variable being replaced. If inserting a term would capture
a free variable, rename the binder first. This matters when two uses of a
transparent definition share the same binder ID.

A node allocated before a variable cannot contain that variable. The
occurrence test uses this ordering to skip old subtrees. Further sharing
comes from caches for occurrences, substitutions, weak heads and symmetric
conversion queries. Hash collisions in the dimension index are resolved
by comparing the complete normal forms.

## Conversion

Weak-head reduction exposes the outer constructor. For instance,
application exposes the function before deciding whether to substitute.
Path application at an endpoint uses the stored endpoint directly,
including for a variable path. Elsewhere a line reduces by substituting
the coordinate into its body.

Conversion can first try congruence on applications of the same function,
evaluations at the same interior coordinate and transports. A failed
shortcut must allow reduction. In the example below the function ignores
its argument, so distinct inputs give equal results.

```jhp title="ignore.jhp"
def ignore : Bool -> Nat = fun(_, zero);
check refl : Path(Nat, ignore(true), ignore(false));
```

Under binders the comparison uses a common variable, freshening when
necessary. Eta for functions and lines compares applications at a fresh
variable or coordinate. Eta for pairs compares projections. Equality
of endpoints alone never identifies two paths.

## Dimensions and faces

A dimension is a join of incomparable meets of sorted literals. For
example, distribution sends `meet(i, join(j, k))` to
`join(meet(i, j), meet(i, k))`. The low bit of each literal records
reversal. Absorption discards supersets of an existing clause.

A face asks **where a dimension equals one**. Each consistent clause then
gives a minimal assignment of endpoints. Unmentioned dimensions stay free.

| Expression | Dimension | Assignments for its face |
| --- | --- | --- |
| `0` | Empty join | None |
| `1` | Empty meet | One empty assignment |
| `meet(i, rev(i))` | Both literals survive | None |
| `join(i, rev(i))` | Two clauses | `i = 0` or `i = 1` |
| `meet(i, rev(j))` | One clause | `i = 1` and `j = 0` |

`disagreement` substitutes each assignment into both terms and returns
the first unequal pair. This operation checks the base of a tube, overlaps,
the images of glued values and the final type comparison of an inferred
partial element. It never changes the ambient context. On an empty face
the equations are vacuous but the body still has to check at its full type.

A system denotes a partial element. Compare the union of its faces first,
then compare the data on all pairwise intersections. Tube bodies share a
fresh direction during comparison. Values in a Glue introduction travel
with their own faces even when the two lists have different orders.

Face unions and intersections drop inconsistent assignments before counting
clauses against the width limit. For example, an eight-clause face requiring
`i = 0` and a nine-clause face requiring `i = 1` have no common corner.
An ordinary interval meet must still retain the opposite literals.

## Transport

Write `coe(i, A(i), x)` for transport from `A(0)` to `A(1)`. Here
`A(i)` is mathematical notation for a type with a free dimension.
A constant family returns its input.

### Functions and pairs

Suppose the domain is `A(i)` and the codomain at `x` is `B(i, x)`.
The same intermediate argument must be used throughout the codomain.

* **Function.** Given a target argument `y : A(1)`, go backward along
  `d(i) = coe(j, A(join(i, rev(j))), y)`. Apply the original function
  to `d(0)` and transport the result in `B(i, d(i))`.
* **Pair.** Given `(x, y)` at the source, go forward along
  `d(i) = coe(j, A(meet(i, j)), x)`. The destination pair has first
  component `d(1)` and second component `coe(i, B(i, d(i)), y)`.

[Swapping a pair](../../examples/cubical/swap.jhp) exercises both
directions as well as a second component whose type mentions the first.

### A path in a varying type

For a square of types `A(i, r)`, transport a source path `p` from the
bottom edge to the top. Its moving endpoints are `a(i) : A(i, 0)` and
`b(i) : A(i, 1)`.

```text
             a(1) ──── result(r) ───▶ b(1)    i = 1
               ▲                       ▲
               │                       │
             a(i)      A(i, r)       b(i)
               │                       │
             a(0) ────── p(r) ──────▶ b(0)    i = 0
             r = 0                   r = 1
```

At a fresh `r` first transport `p(r)` up in `A(i, r)`. The result
lives in `A(1, r)`. Complete the box there. To give each tube the same
target type, transport the endpoint along a new direction `k`.

| Tube | Point at `k = 0` | Coordinates along `k` | Point at `k = 1` |
| --- | --- | --- | --- |
| Left | `(i, 0)` | `(join(i, k), meet(r, k))` | `(1, r)` |
| Right | `(i, 1)` | `(join(i, k), join(r, rev(k)))` | `(1, r)` |

On its own face each tube travels vertically through the remaining
part of its edge. The kernel exposes the resulting line at weak head,
so two transported paths can compare pointwise even when neither input
is an explicit line. [Transporting paths](../../examples/cubical/square.jhp)
checks that comparison in an open context.

### Path induction

Given `p : Path(A, a, b)`, the prefix at `i` is the line
`j ↦ at(p, meet(i, j))`. It begins at `a` and ends at `at(p, i)`.
At `i = 0` the prefix is reflexivity. At `i = 1` it agrees with `p` by
eta. Transport the starting case in the family
`P(at(p, i), prefix(i))`. This is the entire computation of `pathInd`.
For `rewrite` the motive only needs the varying endpoint.

## Composition and filling

The primitive box operation `hcomp` uses a fixed type. For a varying
family `A(i)`, the checker elaborates `comp` and `fill` using transport
and homogeneous composition. This decomposition follows the construction
in [Coquand, Huber and Mörtberg, Lemma 5](https://arxiv.org/abs/1802.01170).

1. Move the base to `A(1)` by transport.
2. For each tube `u(i)`, move its value from `A(i)` to `A(1)` along
   `k ↦ A(join(i, k))`. At the bottom this agrees with the transported
   base. At the top the family is constant.
3. Compose the resulting fixed-type box. With no tubes, return the
   transported base.
4. For a filler at `r`, compose a shorter box using `meet(r, i)` in
   the family and in every tube body. At `r = 0` the tubes are constant.
   At `r = 1` this is the original composition.

An active tube determines the result before the kernel inspects the
remaining tube bodies. If every nonempty tube is constant on its face,
the result is the base. This test compares the entire tube with its
starting value. A loop can have equal endpoints and a varying interior.

For a remaining box, weak-head reduction examines the type.

| Type | Structural computation |
| --- | --- |
| `Pi` | Apply the base and all sides to a fresh argument, then compose the results. |
| `Sigma` | Compose first projections. Use their filler to determine the family for the second projections. |
| `PathP` | Evaluate the base and sides at a fresh coordinate. Add a constant tube on the union of the two endpoint faces. |
| Other | Keep the box available for later substitution. |

[Composing boxes](../../examples/cubical/boxes.jhp) gives examples
with nonconstant sides.

## Glue and equivalences

`Equiv(A, B)` expands to a dependent pair of a map and a proof of
contractibility for every fiber. Its inverse at `y` projects the source
point of that fiber's center. `ua(A, B, e)` builds a line with body
`Glue(B, face(rev(i), A, e))`. For background on composition, Glue and
univalence see [Cohen, Coquand, Huber and Mörtberg, sections 4–7](https://arxiv.org/abs/1611.02108).

For transport through a Glue system supported at the two endpoints of
the transport direction, leave the starting face by its forward map,
transport through the base family and enter the destination face by its
chosen inverse. An absent face contributes no map. The same traversal
through a box of types moves down and up the corresponding tubes.

More general supports can leave a neutral term. The implementation
does not give a computation rule for every open Glue or universe box.
[Univalence](../../examples/cubical/univalence.jhp) checks a particular
construction of the inverse laws and contractible fibers for `U` using
the rules above.

## Testing a change

From the root of a checkout, run the cases that cover the changed rules.

```sh
./dev test lib/jihoo/cubical.jh tests/run/cubical*.jh tests/fail/cubical*.jh
```

* For a new computation rule, check a symbolic example and specialize
  it at both endpoints. Test the actual line body before storing its
  endpoints. Testing only `at(p, 0)` and `at(p, 1)` can miss a faulty body.
* For a new conversion rule, compare in both directions and include a
  nearby pair of terms that must remain different.
* For an example file, add the fixture and expected output to
  [cubical_examples.jh](../../tests/run/cubical_examples.jh) and register
  its [runtime input](testing.md#cubical-proofs).

The [resource limits](../reference/cubical-proofs.md#limits) bound parsing,
distribution of dimension clauses, arena growth, reduction and rendering.
The arena keeps a sticky failure flag. A placeholder returned after
exhaustion can never turn the enclosing command into a successful proof.
