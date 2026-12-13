# Dependent types and cubical proofs

What type should `answer(b)` have if it returns a number for `true` and
a Boolean for `false`? In a dependent function the result type can use
the input. In a cubical proof even a path between types can compute.

The experimental proof language runs in `jihoo prove`, in the
[Jihoo compiler](#using-a-proof-in-jihoo) and as a library. Each proof
below can run in its own `.jhp` file.

[Proof language reference](../reference/cubical-proofs.md) ·
[Inside the kernel](../internals/cubical-kernel.md)

## Try it

Open [Dependent results](../../examples/cubical/intro.jhp) or run the
example from a checkout.

```sh
./dev
out/dev-jihoo prove examples/cubical/intro.jhp
```

```jhp title="answer.jhp"
def Answer : Bool -> U = fun(b, if(b, Nat, Bool));
def answer : Pi(b, Bool, Answer(b)) =
  fun(b, boolInd(b, Answer, succ(zero), false));

check answer(true) : Nat;
check refl : Path(Nat, answer(true), succ(zero));

type answer(true);
eval answer(true);
type answer(false);
eval answer(false);
```

```text
Nat
succ(zero)
Bool
false
```

Read the first two lines of output as “a natural number, one” and
the next two as “a Boolean, false”.

1. **Choose the type.** `U` is a universe of types. `Answer(true)`
   reduces to `Nat` and `Answer(false)` to `Bool`.
2. **Build the value.** `Pi(b, Bool, Answer(b))` names the input `b`
   so the result type can mention it. `boolInd` checks each branch at
   the type chosen for that branch.
3. **Check a fact.** `Path(Nat, a, b)` expresses equality between two
   natural numbers. Here both endpoints compute to `succ(zero)`, so
   the constant path `refl` suffices.

Try replacing `false` in the last argument of `boolInd` with `zero`.
The checker points at the new branch and reports `expected Bool, found Nat`.
A failed file produces no partial output.

## Writing a proof

| Command | What it does |
| --- | --- |
| `def n : Nat = zero;` | Check a definition before making it available. |
| `check n : Nat;` | Verify a claim silently. |
| `type n;` | Print the inferred type, here `Nat`. |
| `eval n;` | Print the reduced term, here `zero`. |

Every command ends in `;`. Use `//` for comments. Each file starts with a
fresh environment. Definitions unfold during checking.

### Work from a goal

A function `fun(x, body)` needs an expected type. Use `?` to stop at an
unfinished part. For example, this line deliberately leaves a hole.

```text
check fun(A, fun(x, ?)) : Pi(T, U, T -> T);
```

The diagnostic shows the goal and the names in scope, using the names
from the function body.

```text
unsolved hole, goal A
  A : U
  x : A
```

If your editor runs [`jihoo lsp`](../reference/command-line.md#language-server)
for `.jhp` files, the diagnostic follows your unsaved edits. Enable
inlay hints to see the results of `type` and `eval` beside their expressions
once the file checks.

The local `x` has exactly the required type. Fill the hole with `x`.
The same function can take its first argument implicitly.

```jhp title="identity.jhp"
def id : implicit(A, U, A -> A) = fun(A, fun(x, x));
type id;
type id(true);
eval explicit(id)(Nat, succ(zero));
```

```text
Pi(A, U, A -> A)
Bool
succ(zero)
```

The definition still binds `A`. At the call `id(true)`, the type of
`true` determines `A`. An expected result can also supply a missing
argument. [Implicit arguments](../../examples/cubical/implicit.jhp)
recovers a type, path endpoints and an index bound this way.

When working without an expected type, write `lam(x, A, body)` with an
inferable body or supply an annotation such as `ann(refl, Path(Bool, true, true))`.

### Keep a value with its type

A dependent pair `Sigma(x, A, B)` lets the type of the second component
mention the first. Here the first component is itself a type.

```jhp title="packet.jhp"
def packet : Sigma(T, U, T) = pair(Bool, true);
check snd(packet) : fst(packet);
type snd(packet);
eval snd(packet);
```

The two queries print `Bool` and `true`. The type checker uses the
definition of `packet` to reduce `fst(packet)`.

## Induction, finite indices and rewriting

Define addition by induction on the first argument. At zero the result
is the second argument. At a successor, apply `succ` to the previous result.

```jhp title="add-zero.jhp"
def add : Nat -> Nat -> Nat = fun(n, fun(m,
  natInd(n, lam(_, Nat, Nat), m, fun(k, fun(ih, succ(ih))))));

def addZero : Pi(n, Nat, Path(Nat, add(n, zero), n)) =
  fun(n, natInd(n, lam(k, Nat, Path(Nat, add(k, zero), k)),
    refl, fun(k, fun(ih, simp(ih)))));
```

Why prove the second definition? `add(zero, n)` computes to `n` even
when `n` is unknown. `add(n, zero)` must wait to see a constructor of
`n`. At the successor step, `ih` proves the result for `k`. The checker
can lift that path through `succ` with `simp(ih)`.

* [Commutative addition](../../examples/cubical/add_comm.jhp) uses
  two such lemmas to prove `add(n, m) = add(m, n)`.
* [Grid cell bounds](../../examples/cubical/cell.jhp) derives
  `i * w + j + 1 ≤ h * w` from strict row and column bounds.
* [Vector lookup](../../examples/cubical/vectors.jhp) uses `Fin(n)`,
  the type of indices below `n`. Its eliminator `finInd` sees both
  the index and the bound.

## Paths and dimensions

A path has a coordinate `i`. At `0` it starts at the left endpoint,
at `1` it reaches the right endpoint. Inside the interval we can evaluate
it, reverse it with `rev`, or shorten it with `meet`. These operations
work even when the path is a variable.

```jhp title="reverse.jhp"
def reverse : Pi(A, U, Pi(x, A, Pi(y, A,
    Path(A, x, y) -> Path(A, y, x)))) =
  fun(A, fun(x, fun(y, fun(p, path(i, at(p, rev(i)))))));
```

To check the new line at `0`, substitute `0` for `i`. The result is
`at(p, 1)`, which is `y`. At `1` the result is `x`. Both ends must
agree with the signature.

### Move a value along a path

For `p : Path(A, a, b)`, `rewrite(p, P, x)` carries `x : P(a)` to
`P(b)`. Use `pathInd(p, P, z)` when the result also depends on the
path itself. Its starting case is `z : P(a, refl)`.

If the **type** varies along the line, use `PathP(i, T, a, b)`.
The value `a` belongs to `T` at `0`, and `b` belongs to `T` at `1`.
The following definition records a whole journey along a path of types.

```jhp title="carry.jhp"
def carry : Pi(A, U, Pi(B, U, Pi(p, Path(U, A, B), Pi(x, A,
    PathP(i, at(p, i), x, transport(j, at(p, j), x)))))) =
  fun(A, fun(B, fun(p, fun(x, fill(i, at(p, i), x)))));

eval at(carry(Bool, Bool, refl, true), 1);
```

`transport` gives the destination. `fill` also keeps the intermediate
points. For this constant trip the last line prints `true`.

## Faces, composition and univalence

### Complete a square

Given a path `p` from `x` to `y` and `q` from `y` to `z`, keep the
left side at `x` and run `q` up the right side. Call the whole filling
`square(p, q)` and its top edge `then(p, q)`.

```text diagram="cubical-square"
     x ---- then(p,q) ----> z
     |                      ^
refl |     square(p,q)      | q
     |                      |
     x -------- p --------> y
    r=0                    r=1
```

At each horizontal coordinate `r`, start at `at(p, r)`. The first
face applies where `rev(r)` equals `1`, the second where `r` equals
`1`. The vertical coordinate `j` belongs to the body of each face.

```jhp title="compose.jhp"
def then : implicit(A, U, implicit(x, A, implicit(y, A, implicit(z, A,
    Path(A, x, y) -> Path(A, y, z) -> Path(A, x, z))))) =
  fun(A, fun(x, fun(y, fun(z, fun(p, fun(q,
    path(r, comp(_, A, at(p, r),
      face(rev(r), j, x), face(r, j, at(q, j))))))))));
```

`comp` returns the top point at `r`. Replacing `comp` with `fill`
gives a vertical path to that point. [Filling a square](../../examples/cubical/filling.jhp)
checks all four edges. [Transporting paths](../../examples/cubical/square.jhp)
lets the type vary in both directions. [Composing boxes](../../examples/cubical/boxes.jhp)
shows how `hcomp`, composition in one fixed type, acts on functions,
dependent pairs and paths.

### A loop that flips a Boolean

A path from `Bool` to `Bool` can do more than return its input.
[Boolean negation](../../examples/cubical/negation.jhp) proves that
negation is an equivalence and turns it into a loop with `ua`.

```sh
out/dev-jihoo prove examples/cubical/negation.jhp
```

| Journey | Input | Output |
| --- | --- | --- |
| Forward | `true` | `false` |
| Forward | `false` | `true` |
| Backward | `true` | `false` |
| Twice by transport | `true` | `true` |
| Twice by composition | `true` | `true` |

The computation works for a variable equivalence `e` too. Its first
projection `fst(e)` is the forward map.

```jhp title="ua-beta.jhp"
def beta : Pi(A, U, Pi(B, U, Pi(e, Equiv(A, B), Pi(x, A,
    Path(B, transport(i, at(ua(A, B, e), i), x), fst(e)(x)))))) =
  fun(A, fun(B, fun(e, fun(x, refl))));
```

[Swapping a pair](../../examples/cubical/swap.jhp) moves data between
different types. [Univalence](../../examples/cubical/univalence.jhp)
goes further and proves the inverse laws for converting between paths
and equivalences. It contains only definitions and checks, so a successful
run is silent.

## Using a proof in Jihoo

Use a closed `Fin` value to choose the middle element of a fixed array.
`fzero(one)` is index zero with bound two. `fsucc` increments the index
and the bound together, yielding index one with bound three.

```jihoo
const WIDTH = cubical_eval("eval succ(succ(succ(zero)));")

#[no_alloc]
#[no_panic]
fn middle(comptime T: Plain, xs: [T; WIDTH]) -> T {
    fin_at(
        xs,
        "def one : Nat = succ(zero);",
        "def three : Nat = succ(succ(one));",
        "def i : Fin(three) = fsucc(fzero(one));",
        "check refl : Path(Nat, toNat(i), one);",
        "eval i;"
    )
}

fn main() {
    println(middle([10, 20, 30]))
    println(middle(["red", "green", "blue"]))
}
```

[Run the array example](../../examples/cubical.jh) to see `20` and `green`.
Each call joins its proof literals with newlines. The compiler checks
the array length and index and emits an ordinary projection and copy.
Ownership rules still apply to the result. For dynamic slices see
[certified extents](extents.md).

Use `cubical_check` for a proof with no program result. For input supplied
at run time, `import jihoo.cubical` and call `cubical.prove(source)`.
See the [compiler and library interfaces](../reference/cubical-proofs.md#jihoo-interfaces).

## Scope and limits

The proof language has built-in inductive families and transparent,
nonrecursive definitions. Ordinary Jihoo types retain their ownership
and specialization rules. General inductive declarations, higher inductive
types and interactive proof states in the language server are outside the
current implementation.

Some open compositions and transports stay symbolic. Extracting a scalar
requires a concrete constructor. The checker enforces [resource limits](../reference/cubical-proofs.md#limits)
and has no formal proof of soundness or canonicity. The [FVDD checker](../internals/fvdd.md)
and its Lean proofs cover separate obligations.
