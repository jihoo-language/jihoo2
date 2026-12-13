# Dependent types and cubical proofs

The experimental proof language lets a type depend on a value and a path
between types carry a computation. For example, an equivalence that swaps
the two values of `Bool` gives a loop from `Bool` to itself. Moving `true`
along that loop computes to `false`. The endpoints alone would tell us
nothing about the operation to run.

## Try it

From the checkout root, build the development compiler and check two
standalone proof files.

```sh
./dev
out/dev-jihoo prove examples/cubical/negation.jhp
out/dev-jihoo prove examples/cubical/univalence.jhp
```

[Negation](../../examples/cubical/negation.jhp) prints five lines. The
first two apply the equivalence to each Boolean. The third goes backwards.
The last two go around twice, first by nesting transports and then by
composing the paths.

```text
false
true
false
true
true
```

[Univalence](../../examples/cubical/univalence.jhp) checks a general proof
and prints nothing on success. A source error stops the file and discards
all output. Use `--error-format=json` for a machine-readable location.

## Writing a proof

Save this as `id.jhp` and run `out/dev-jihoo prove id.jhp`.

```text
def id : implicit(A, U, A -> A) = fun(A, fun(x, x));
check refl : Path(Bool, id(true), true);
eval explicit(id)(Nat, succ(zero));
```

Every command ends in `;`. A `def` checks a value against its signature
before making it available to later commands. A `check` checks a term at a
type. An `eval` infers the type and prints the reduced term. Definitions
are transparent, and each file starts with a fresh environment. Use
`//` for comments. Names use ASCII letters, underscores and trailing digits.

| Form | Meaning |
| --- | --- |
| `U`, `U1`, `U2`, … | Noncumulative universes. `U` is `U0` and `U : U1`. |
| `Pi(x, A, B)` | Functions taking `x : A` to a result of type `B`, which may mention `x`. |
| `A -> B` | `Pi(_, A, B)`. Arrows associate to the right. |
| `fun(x, body)`, `lam(x, A, body)` | A lambda checked at an expected function type, or a lambda with an explicit domain whose body has an inferable type. |
| `f(x, y)` | Apply a curried function to two arguments. |
| `Sigma(x, A, B)` | Pairs whose second component has type `B` at the first component. |
| `pair(x, y)`, `fst(p)`, `snd(p)` | Pair construction and projections. |
| `ann(term, A)` | Check a term at `A` where the checker needs to infer a type. |
| `?` | Stop with the current goal when known and the local context. Holes never count as proofs. |

Products and sums live at the larger of the two universe levels. Checking
uses computation, renaming of bound variables and eta for functions,
pairs and paths. The checker distinguishes different paths with the same
endpoints.

Leading `implicit` parameters in a definition signature elaborate to
ordinary dependent functions. The body binds them explicitly. At a named
call, put the explicit arguments in one argument list. The checker matches
argument types and, when given, the expected result type. It can infer
universe-checked types and natural indices through constructors such as
`Fin` and `succ`. This is bounded first-order matching. When it cannot
recover an argument, supply all arguments with `explicit(f)(...)`.

## Induction, finite indices and rewriting

`Bool` has constructors `true` and `false`. `if(b, t, f)` chooses between
two values of the same type. The more general `boolInd(b, P, t, f)`
returns a value of type `P(b)`, with branches at `P(true)` and `P(false)`.

`Nat` has constructors `zero` and `succ(n)`. In `natInd(n, P, z, s)`,
the base is a proof of `P(zero)` and the step takes a predecessor `k`
and the induction hypothesis at `k` to a proof at `succ(k)`. The same
eliminator computes values and types. For example, this proof uses
induction to show that adding zero on the right preserves every number.

```text
def add : Nat -> Nat -> Nat = fun(n, fun(m,
  natInd(n, lam(_, Nat, Nat), m, fun(k, fun(ih, succ(ih))))));
def addZero : Pi(n, Nat, Path(Nat, add(n, zero), n)) =
  fun(n, natInd(n, lam(k, Nat, Path(Nat, add(k, zero), k)),
    refl, fun(k, fun(ih, simp(ih)))));
```

* `refl` closes a path in a constant type when the endpoints agree by
  computation.
* `simp(p, q, ...)` searches for a chain of checked paths in the goal's
  type. It can reverse a hint and lift it through successors of natural
  numbers. The checker replays the steps and checks their endpoints.
* `rewrite(p, P, x)` moves `x : P(a)` to `P(b)` along a path `p` from
  `a` to `b`. It elaborates to `transport(i, P(at(p, i)), x)`.

[Commutativity](../../examples/cubical/add_comm.jhp) uses two induction
lemmas. [The rectangular cell proof](../../examples/cubical/cell.jhp)
derives `i * w + j + 1 ≤ h * w` from strict row and column bounds. This
ports the natural-number obligation of
[certified extents](extents.md). The existing [FVDD](../internals/fvdd.md)
checker and Lean proofs still cover their own rules and machine arithmetic.

`Fin(n)` represents an index below `n`. `fzero(k)` has type
`Fin(succ(k))`. If `x : Fin(k)`, then `fsucc(x) : Fin(succ(k))`.
`toNat(x)` forgets the bound. In `finInd(x, P, z, s)`, the motive
`P(n, i)` sees both the size and the index. The base takes `k` and
handles `fzero(k)`. The step takes `k`, an index `j : Fin(k)` and
the induction hypothesis at `j` to handle `fsucc(j)`.
[Vector lookup](../../examples/cubical/vectors.jhp) infers the vector
length from a finite index. Induction recurses only on a constructor's
predecessor. Definitions cannot refer to themselves.

## Paths and dimensions

A dimension is either endpoint `0` or `1`, a bound dimension name, or
a combination using `rev(i)`, `meet(i, j)` and `join(i, j)`. The
interval is a free De Morgan algebra. For example, `meet(i, rev(i))`
does not reduce to zero, even though there is no face where it equals one.
Dimensions are separate from ordinary terms.

`PathP(i, A, a, b)` requires `a : A[0/i]` and `b : A[1/i]`. A line
`path(i, t)` must have type `A` throughout and agree with both endpoints.
`Path(A, a, b)` uses a constant family. `at(p, r)` evaluates a path at a
dimension. Even a variable path computes at its two endpoints. Function
extensionality follows by evaluating a pointwise path under a lambda.

```text
def ext : Pi(f, Bool -> Bool, Pi(g, Bool -> Bool,
    Pi(h, Pi(x, Bool, Path(Bool, f(x), g(x))), Path(Bool -> Bool, f, g)))) =
  fun(f, fun(g, fun(h, path(i, fun(x, at(h(x), i))))));
```

`transport(i, A, x)` moves a value from `A[0/i]` to `A[1/i]`. A
constant family returns its input. Function domains travel backwards.
In a dependent pair, the line traced by the first component determines
the type family for the second. [Swapping two fields](../../examples/cubical/swap.jhp)
exercises both directions between distinct types.

## Faces, composition and univalence

A face `r` is active where `r = 1`. The checker restricts terms to each
consistent assignment of endpoints that makes the face active. It checks
overlaps by taking the meet of two faces.

* `hcomp(A, base, face(r, j, t), ...)` fills a box in a fixed type `A`.
  Each tube `t` starts at `base` on its face. Tubes must agree throughout
  their shared faces. On a fully active face the result is its tube at
  `j = 1`. Constant tubes return the base.
* `Glue(B, face(r, A, e), ...)` attaches types `A` to a base type `B`
  using equivalences `e : Equiv(A, B)`. Both the types and equivalences
  must agree on overlaps. The type computes to `A` on an active face and
  to `B` when every face is empty.
* `glue(G, b, a, ...)` takes one value per face of `G` in declaration
  order. Each must map to `b` on its face and agree with the other values
  on overlaps. `unglue(G, x)` projects to the base.

For `f : A -> B`, a fiber at `y` is `Sigma(x, A, Path(B, f(x), y))`.
An `Equiv(A, B)` pairs `f` with a function giving a center of every
fiber and a path from that center to every point of the fiber. The types
must share a universe. The inverse takes the first projection of a center.

The checker expands `V(i, A, B, e)` to `Glue(B, face(rev(i), A, e))`.
Then `ua(A, B, e)` is the line through these types. Transport across
the glued face uses the forward map on the way out and the chosen
inverse on the way in. The following computation law checks with
arbitrary types and a variable equivalence.

```text
def beta : Pi(A, U, Pi(B, U, Pi(e, Equiv(A, B), Pi(x, A,
    Path(B, transport(i, at(ua(A, B, e), i), x), fst(e)(x)))))) =
  fun(A, fun(B, fun(e, fun(x, refl))));
```

The [univalence proof](../../examples/cubical/univalence.jhp) builds
`pathToEquiv` from transport. It proves the fibers of that function
contractible and checks the two inverse laws `uaBeta` and `uaEta`.
The design draws on the [cubical type theory of Cohen, Coquand, Huber
and Mörtberg](https://arxiv.org/abs/1611.02108), especially sections 5–7.

## Using a proof in Jihoo

Proof literals are joined with newlines. Each call starts a fresh proof
environment. The compiler checks them while lowering the enclosing instance.

```jihoo
const N = cubical_eval("eval succ(succ(zero));")

#[no_panic]
fn second(xs: [i64; N]) -> i64 {
    fin_at(xs, "def i : Fin(succ(succ(zero))) = fsucc(fzero(zero));", "eval i;")
}

fn main() {
    cubical_check("check refl : Path(Bool, true, true);")
    println(second([10, 20]))
}
```

`cubical_check` returns unit. `cubical_eval` requires exactly one
`eval` that computes to a concrete Boolean or natural number. It gives a
Jihoo `bool` or `i64`. `fin_at` requires one concrete `Fin` result and
a fixed-size array of Plain elements. The compiler independently checks the
extracted size against the array length and the value against that length.
Only the ordinary array projection and copy reach MIR. Borrow checking still
tracks the source of views. For a dynamic slice use [certified
extents](extents.md) or ordinary checked indexing.

For source supplied at run time, `import jihoo.cubical` and call
`cubical.prove(source)`. It returns `Result(String, cubical.Error)`
with the output or a byte offset and message. This runs the checker
as library code in the program.

## Scope and limits

The proof language has built-in inductive families. A general inductive
declaration language, recursive definitions, higher inductive types and
proof-state editing in the LSP are outside this experiment. Ordinary Jihoo
types retain their existing ownership and specialization rules.

Face bodies must type-check in the full context. Only their equations use
the restricted contexts. Transport computes across endpoint-supported
systems, including squares of types. Some more general compositions and
transports stay symbolic. Scalar extraction rejects a stuck result. The
checker has no formal soundness or canonicity proof.

The reader limits a file to 100,000 expressions and nesting depth 128.
Systems have at most 16 faces. Dimension normal forms have at most 64
clauses with 64 literals each. The checker also limits reduction depth,
work, arena size and printed output. Exhaustion rejects the file.
