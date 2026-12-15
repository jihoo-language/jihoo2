# Running a path file

Use `./kernel/route` to check data files with the standalone
[kernel](dependent-kernel.md#try-a-proof). The wrapper builds the
executable with the pinned Lean toolchain. It reads a file, or standard
input if you omit the path or pass `-`. Ordinary Jihoo builds do not
run this tool.

```sh
./kernel/route <<'EOF_PATH'
(path negate (ua bit bit flip flip))
(run negate yes)
(check negate no yes)
(square bit bit (trans negate negate) (refl bit))
EOF_PATH
```

```text
no : bit
ok
ok
```

The first line proposes a function and its inverse. The checker verifies
both directions. Try replacing the second `flip` with `(lam bit (var 0))`.
The round trip then sends `no` to `yes`, and the command fails before
printing results. Form numbers start at one. Use `--` for line comments.

## Transport and filling

[The transport example](../../kernel/samples/transport.sexp) checks
a change of type between lines of bits and bits, composes it with
negation and fills a box at two different coordinates.

```sh
./kernel/route kernel/samples/transport.sexp
```

```text
(line bit) -> bit
ok
yes : bit
ok
no : bit
(dlam yes) : (line bit)
```

| Command | Result |
| --- | --- |
| `(path name p)` | Check and bind a path for later commands. Names must be unique. |
| `(infer p)` | Print its normalized source and target types. |
| `(run p x)` | Transport the input, printing the result and its type. |
| `(check p x y)` | Check both endpoints and conversion of the output to `y`. |
| `(same p q)` | Infer the endpoints and prove agreement on a symbolic input. |
| `(square D E p q)` | Check that both paths from `D` to `E` act alike on every input. |
| `(fill A ((r p) ...) (s ...) x)` | Check the walls, then compute the missing face at the given coordinates. |
| `(emit p)` | Generate both directions of a loop on triples of bits. |

A named definition is checked once. Its result and inverse can be
[reused](kan.md#sharing-named-paths) by later commands. Definitions
cannot refer to themselves or to a name declared later in the file.

Each wall starts at `A` and applies wherever its guard `r` equals one.
If `A` is written as a finite domain, the checker uses the complete
comparison on overlaps. Other core types use symbolic comparison.
An inconclusive comparison rejects the file and reports the overlap
where a proof is missing. Wall numbers in the file start at one.
The coordinates `s` replace dimensions starting at zero. Unspecified
dimensions stay free. All overlaps must agree even if the supplied
coordinates are elsewhere. For example, the following command fails
on the face where dimensions zero and one are both one.

```sh
echo '(fill bit (((i 0) (refl bit)) ((i 1) (ua bit bit flip flip))) (0 0) yes)' | ./kernel/route
```

## Checking types without enumerating them

Use `iso` with arbitrary core types when you can show that both round
trips reduce to the input. The following file exchanges a type and
a bit, reconstructs a line at a fresh dimension, repacks a dependent
pair and applies a dependent function to its argument.

```sh
./kernel/route kernel/samples/universe.sexp
```

In [the example](../../kernel/samples/universe.sexp), `exchange` has
source `(prod (univ 2) bit)` and target `(prod bit (univ 2))`. The
command `(same exchange (swap (univ 2) bit))` proves that the proposed
program acts just like the built-in swap. No list of types is needed.

`iso` and `same` check a sufficient condition by conversion. Before
comparing paths, the checker [cancels matching inverses](kan.md#cancelling-inverse-programs)
and discards identity programs in compositions. A failed
conversion means that this particular proof did not work. For a
finite domain, use `ua` and `square` to ask for a complete decision.
For example, two toggles with different implementations of the same
predicate can leave symbolic branches that disappear on every
concrete input.

## Generating native code

[The word example](../../kernel/samples/words.sexp) sends `(x,y,z)` to
`(y,z,x ^ (y & z))`. The checker derives the inverse by reversing the
path. To compile both directions into one object file, run

```sh
./dev
./kernel/route kernel/samples/words.sexp > out/words.jh
out/dev-jihoo emit-obj -O3 --release --lib out/words.jh -o out/words.o
./kernel/bench --check-only
```

The generated `jihoo_forward` and `jihoo_backward` take three writable
`u64` arrays and an `i64` length. Use disjoint arrays of at least that
many elements for a round trip. Each iteration reads all three words
before writing them back. Each bit position runs the same transformation.
A file may contain one `emit`. In that case standard output contains only
the Jihoo source and other results go to standard error.

The [proofs](kan.md#checking-raw-path-expressions) cover checking the
parsed expressions and evaluating the bitwise circuits. The text reader,
printer, Jihoo compiler and native execution are outside that proof.
The benchmark also generates the same source by
[transport around a circle](higher.md#generating-jihoo-code). It checks
both paths against the embedded program and the compiled loops against C.

## Syntax

A path is an earlier name or one of the following forms.

| Path | Meaning |
| --- | --- |
| `(refl A)` | Identity at type `A`. |
| `(iso A B f g)` | Check both inverse laws by conversion between arbitrary types. |
| `(ua D E f g)` | Use proposed inverse functions between finite domains. |
| `(toggle A f)` | Keep the first component of type `A` and flip the second bit when `f` returns `yes`. |
| `(swap A B)` | Exchange two components. |
| `(assoc A B C)` | Change `((a,b),c)` to `(a,(b,c))`. |
| `(reverse p)` | Use the inverse. |
| `(trans p q)` | Follow `p` with `q`. The middle types must agree. |
| `(prod p q)` | Apply the two paths to separate components. |
| `(block n p)` | Apply `p` to a balanced product of `2^n` inputs. |

Finite domains `D` and `E` are `bit`, `(prod D E)` and `(line D)`.
Both domains and types accept `(block n A)` for a balanced product of
`2^n` copies. Try the [wide example](../../kernel/samples/wide.sexp)
with `./kernel/route kernel/samples/wide.sexp`. Its four squares use
inverse cancellation, [symbolic comparison](kan.md#comparing-programs-on-a-variable)
and [case analysis on individual bits](kan.md#splitting-input-bits).

Exhaustive checks can take exponential time in the number of bits.
Use structural operations such as `prod`, `toggle` and `block` to reuse
proofs for larger types.

Types and values use the same core term syntax. The short names `bit`,
`yes`, `no` and `flip` expand to closed terms. Indices count outward
from zero. An ordinary binder and a dimension binder have separate
indices. In `(pair x y B)`, `B` describes the second component's type
under a binder for the first. The abbreviation `(prod A B)` shifts `B`
under that binder automatically.

```text
term ::= bit | yes | no | flip | (var n) | (univ n)
       | (pi A B) | (lam A t) | (app f x)
       | (sigma A B) | (prod A B) | (block n A) | (pair x y B) | (fst p) | (snd p)
       | (line A) | (dlam t) | (dapp p r)
dim  ::= 0 | 1 | (i n) | (rev r) | (meet r s) | (join r s)
```
