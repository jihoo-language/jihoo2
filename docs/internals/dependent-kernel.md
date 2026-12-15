# Standalone dependent type checker

The [kernel](../../kernel/) checks an explicit term against a separate
goal. It is a Lean library with its own build. The Jihoo compiler, standard
library and playground have no dependency on it. Ordinary Jihoo builds
and tests work offline with the bundled seed.

## Try a proof

Use Lake with the [pinned Lean toolchain](../../kernel/lean-toolchain).
There are no external Lean packages. From the checkout root, run

```sh
cd kernel
lake build
lake env lean --stdin <<'EOF_LEAN'
import Examples
open Jihoo Jihoo.Tm Jihoo.Examples
#eval (evaluate bit (app flip no)).map (fun r => decide (r.val = yes))
#eval (check transitivity compose).isOk
#eval (check (equal (app flip no) no) (reflexivity yes)).isOk
#eval (checkPath sampleType (sample Dim.zero) (sample Dim.one) sweep).isOk
#eval (checkPath sampleType (sample Dim.zero) (sample Dim.zero) sweep).isOk
#eval (checkCube sampleType tile edges).isOk
#eval (checkCube sampleType tile bent).isOk
#eval (checkCube sampleType (inferredTile bentCoord) bent).isOk
#eval around.toOption.map (fun f => f.val.top == diagonal)
EOF_LEAN
```

```text
Except.ok true
true
false
true
false
true
false
true
some true
```

The [examples](../../kernel/Examples.lean) encode a Boolean as a function
that chooses one of its two inputs. Swapping the inputs implements
negation. The first line checks the type of `flip no`, normalizes it and
compares the result with `yes`.

The next two lines use Leibniz equality. Given a predicate and evidence
that it holds on the left, a proof must supply evidence on the right.
Composing two such proofs gives transitivity. Reflexivity proves
`flip no = yes` by computation. Changing the right endpoint to `no`
makes the same candidate fail. The computation and the proof use only
the rules below.

The next pair checks a [path between functions](#paths). Changing the
requested right endpoint changes the verdict. The next three lines
check [a square](#cube-boundaries) with two different left edges, then
construct a new interior for the changed boundary. The last line
compares a [composite path](#path-composition) with a diagonal.

## What the checker decides

[Rules.lean](../../kernel/Kernel/Rules.lean) contains the specification.
Variables count outward from zero. The body of a function and the
codomain of a dependent function or pair bind a variable. A pair
`pair x y B` includes the family `B` in which index zero stands for the
first component. If `x` has type `A`, the checker verifies that `B` is
a type under `A` and checks `y` at `B[x]`. The second projection of
`p : Σ (x : A). B` has type `B[fst p]`.

Universes are predicative with exact levels. `U i` has type `U (i+1)`.
Products and sums take the maximum of their two levels. Conversion
means reducing to a common term by function or interval beta reduction
and pair projection.
The rules include reduction under binders and in type annotations.

The [implementation](../../kernel/Kernel/Check.lean) starts in the empty
context. It checks that the goal is a type before comparing it with the
type inferred for the candidate. Success carries a derivation for the
original inputs and reports the universe level of the goal. In particular,
submitting a malformed goal cannot make a malformed proof acceptable.

## Interval expressions

[Interval.lean](../../kernel/Kernel/Interval.lean) implements the
[De Morgan interval used in Cubical Agda](https://agda.readthedocs.io/en/latest/language/cubical.html#the-interval-and-path-types).
Dimensions have two endpoints, meet, join and reversal. The lattice
generators for `i` and `~i` are independent. Testing just the two
endpoints would wrongly identify `i ∧ ~i` with zero and `i ∨ ~i` with one.
`Dim.interior` proves both distinctions for every variable.

An ordered decision tree branches on a variable and its polarity.
Each branch skips irrelevant literals. Equal children collapse, and
the low child implies the high child. `Dim.ext` proves that agreement
on all literal assignments implies structural equality. Substitution
rebuilds the diagram so that identifying variables, changing their order
or replacing one by a compound expression preserves these invariants.

## Dependent lines

`line A` is the type of sections of a family `A` over the interval.
Both `line A` and the abstraction `dlam t` bind dimension zero. The
index of an ordinary term variable stays the same under these binders.
The type of `dapp p r` specializes the family of `p` at `r`. Applying
`dlam t` substitutes the coordinate for the bound dimension in `t`.
Dimensions are separate from ordinary types. A term can be closed in
ordinary variables and still describe a cube with free dimensions.

In the examples, `reverse_section` checks a function that reverses a
line in an unknown family `A`. Its result at `i` has type `A (~i)`.
`sample_at` computes a nonconstant line of functions. Its left and right
ends evaluate a supplied line of Booleans at zero and one respectively.

The theorem `evaluate_dsub` proves that specializing a successful
evaluation gives the same normal form as evaluating the specialized
input. This applies to faces, diagonals and arbitrary interval expressions.

## Paths

[`checkPath A x y p`](../../kernel/Kernel/Path.lean) checks a dependent
path. The family `A` binds dimension zero. The checker verifies `p : line A`,
`x : A[0]` and `y : A[1]`, then compares `p 0` with `x` and `p 1` with `y`
by conversion. It normalizes the line once and specializes it at each
end. An error identifies either the line or the failing endpoint.
`checkPathIn` accepts an open context with a proof of well-formedness.
When a proposed endpoint is literally the computed normal form,
preservation supplies its type. A different term is independently
type checked before comparing normal forms. The same rule applies
to cube boundaries.

The example `sweep` takes a coordinate `i` and returns the function
`λ p. p i`. The theorem `sweep_path` constructs its path by abstracting
the input line `p`. The two functions at its ends have distinct normal
forms. The theorem `wrong_end_rejected` shows that requiring the left
function at both ends fails.

`HasPath` is a judgment in Lean over terms of the core. A `line` may
appear inside a function type. Its endpoint constraints are checked
separately. The proofs include reflexivity, reversal, dependent
congruence and function extensionality for explicit lambda endpoints.
There is no eta rule for arbitrary functions.

## When transport is possible

For arbitrary `F : line (U i)`, can one turn an input of type `F r`
into a result of type `F s`? [The theorem
`transport_iff`](../../kernel/Kernel/Transport.lean) proves that the
type `Π (F : line (U i)). F r → F s` has a term exactly when `r = s`.
For the forward direction, apply the proposed function to a fresh
family and a fresh input. Of all possible normal forms, only the input
could have the required type. This forces the two coordinates to agree.

In the examples, `movingType r` asks for such a function from zero to
`r`. There is a checked path of types from `movingType 0` to
`movingType 1`. The former has the identity function as an inhabitant.
The latter has none. In `returningType` the coordinate is `i ∧ ~i`,
so the identity fits at both ends. The theorem `returning_empty` still
excludes every section through the interior.

For a **fixed family** `A`, `checkLift A` decides whether a section
can start at an arbitrary fresh `x : A[0]` and compute to `x` at zero.
The theorem `strictLift_iff` proves this is possible exactly when the
whole family is convertible to the constant family at `A[0]`. Dimension
substitution preserves normal forms, so a normal body specializing to
the variable `x` must already be that variable. The test normalizes
the family once. On success, `CanLift.path` gives the constant section
for each input. For example, `checkLift hiddenBit` succeeds after
interval beta reduction. A particular input may admit a section even
when this uniform test fails.

These results apply to the present reduction and typing rules. General
transport needs more structure. In the [groupoid model](kan.md), every
family carries an action on paths. Transport in that extension can
change a Boolean even along a loop with identical endpoints.
The [higher checker](higher.md) gives fibrant types their own syntax
with dependent paths, Glue and a computational univalence proof.

## Cube boundaries

[`checkCube A t sides`](../../kernel/Kernel/Cube.lean) checks a proposed
filling `t : A` in any number of dimensions. A side gives a condition
`r` and a required value. For every dimension substitution making
`r = 1`, that value must be well typed and convertible to the restriction
of `t`. A failed side reports its zero-based index, the coordinates that
were fixed and the mismatch.

[The face solver](../../kernel/Kernel/Face.lean) computes a finite list
of coordinate restrictions. Each one satisfies the condition, and every
solution factors through one of them. Unspecified coordinates remain
variables. For example, `i ∨ ~i = 1` gives two faces. The impossible
condition `i ∧ ~i = 1` requires no values. The checker always verifies
the interior.

In `tile`, a function samples its argument at `i ∧ j`. The helper
`square` lists the left, right, bottom and top edges, in that order.
The expected sampling coordinates are `0`, `j`, `0` and `i`. The
`bent` example changes the left edge to `j ∧ ~j`. It agrees at every
corner. The theorem `bent_rejected` proves that checking the full edge
catches the error.

`HasPath.connection` constructs this shape for any dependent path.
`Fills.compatible` proves agreement of accepted sides on their entire
intersection.

### Checking partial elements

[`checkBoundary A sides`](../../kernel/Kernel/System.lean) checks the
type `A`, each side on its own faces and agreement on each pairwise
intersection. It needs no proposed interior. A conflict reports the
two zero-based side indices and the face where their values disagree.
`no_filling` proves that a rejected boundary has no filling.

A coherent boundary can still have no interior. The example `opposite`
places `yes` and `no` on the two disjoint ends of a line. The two faces
never meet, so the check succeeds. The theorem `Fills.erase_agreement`
requires even disjoint sides of a single filling to have convertible
erasures. The two Booleans have distinct erased normal forms, which
rules out every candidate in `opposite_unfillable`.

For the [Boolean type](../../kernel/Word/Boolean.lean), `Word.fill`
decides existence of an interior in the empty ordinary context. It
tries both normal Booleans. `Word.fill_iff` proves that success is
equivalent to existence of a filling, including with free dimensions.

### Constructing a filling along a line

[`fillLine A p walls`](../../kernel/Kernel/Fill.lean) takes a line
`p : line A`. Each wall gives a face condition and the coordinate at
which to evaluate the line there. The operation returns an interior
coordinate `r` with a proof that `p r` has type `A[r]` and fills all
the walls. This construction also works with a varying family.

[`Dim.solve`](../../kernel/Kernel/Extension.lean) restricts each requested
coordinate to each consistent face of its condition, meets the result
with that face's literals, and joins the pieces. It then checks this
candidate against all faces. `Dim.solve_iff` proves that a solution exists
exactly when the coordinates agree on every intersection.
`Dim.Extends.least` proves that any other solution is true on at least
the same literal assignments.

For `sweep` with `walls Dim.zero`, the solver constructs `i ∧ j`. With
`walls bentCoord` it produces a different coordinate. The previous
interior fails the changed boundary, and `bent_filled` proves the new one
succeeds. The solver requires compatible coordinates even when a constant
line could hide their disagreement. General composition in arbitrary
types remains outside this construction.

### Path composition

[`composePaths A x y z p q`](../../kernel/Kernel/Compose.lean) first
checks paths `p` from `x` to `y` and `q` from `y` to `z` in a fixed type
`A`. It looks for a square with left edge constantly `x`, bottom edge
`p` and right edge `q`. The proposal comes from interpolating the
interval expressions in the normal forms of the two paths. The
checker then verifies the proposed term against its type and all three
edges. A failed proposal leaves open whether another filling exists.

On success, `f.val` is the entire square. `Composes.path` proves that
`f.val.top` connects `x` to `z`. In the example `around`, both paths
observe a square of Booleans. The first observes it at `(i, 0)`, the
second at `(1, j)`. The generated square observes it at `(i, i ∧ j)`,
so the top edge is the diagonal `(i, i)`. The example also gives an
explicit derivation of the three edges in `around_square`.

## Erasure

[`Tm.erase`](../../kernel/Kernel/Erasure.lean) removes the interval
binders, coordinates, applications to dimensions and annotations.
The runtime language has variables, unit, functions, applications,
pairs and projections. It keeps ordinary arguments, including an
explicit type argument translated to unit.

`execute goal candidate` first checks both terms. It then calls
[the runtime evaluator](../../kernel/Kernel/Runtime.lean) with the erased
program. `execute_correct` proves that this yields exactly the same
result as full evaluation followed by erasure, including on errors.
The proof uses typing to exclude new redexes exposed by dropping a
dimension binder.

`HasPath.execute_eq` proves that the endpoints of a checked path in
the empty context have the same runtime result, even when their types
differ. For example, `sample 0` and `sample 1` both erase to the identity
function. This result applies to the current calculus. Any extension
that can compute on paths must revisit the erasure proof.

## From Booleans to words

[`Word.compile`](../../kernel/Word.lean) takes a closed function of three
Church Booleans. It verifies the type before running the erased evaluator
on all eight inputs. [Canonicity](../../kernel/Word/Boolean.lean) proves
that every normal Boolean chooses its first or second argument. The eight
results therefore specify a truth table.

[The expression search](../../kernel/Word/Gate.lean) uses constants,
the three inputs, AND, OR and XOR. It keeps a small expression for each
table it finds. The compiler checks the table of the proposed expression
against a direct expansion of the source function. It falls back to the
expansion if the lookup or comparison fails. The proof needs no
assumption about the quality or completeness of the search.

`compile_word` proves that each bit of the resulting expression, at
any word width, gives the Boolean to which the original application
reduces. `compile_path` proves that functions connected by a checked
path compile to identical expressions. For example, `selectAt 0` and
`selectAt 1` both compile to `z ^ (x & (y ^ z))`. The tests generate
source terms for all 256 truth tables and check the resulting bits and
expression sizes.

### Reversible transformations

[The circuit compiler](../../kernel/Word/Circuit.lean) takes a
[verified universe path](kan.md#checking-paths-between-core-types)
from a triple of Booleans to itself. Each of the eight assignments
supplies all three output bits. The compiler synthesizes one expression
per output and fuses compositions into the same three expressions.
`Circuit.bit_word` relates every output bit at every width to transport
along the path. `Circuit.left` and `Circuit.right` prove that compiling
the reverse path gives a two-sided inverse. Two paths give identical
expressions exactly when there is an endpoint-fixed square between them.

The [example](../../kernel/Examples/Reversible.lean) checks a cyclic
permutation and a controlled flip. Their composition maps
`(x, y, z)` to `(y, z, x ^ (y & z))`. Its inverse maps
`(x, y, z)` to `(z ^ (x & y), x, y)`. This holds bit by bit and
therefore also for three whole words.
The printer compares these paths with independently verified
[compositions of swaps, regrouping and a controlled bit flip](kan.md#composing-proofs-without-enumerating-the-inputs)
before emitting the latter.

### Native comparison

Run the [native check](../../kernel/bench) from the checkout root on a
supported Linux host with the pinned Lean toolchain, Python 3 and a C
compiler. The last command also requires the optional LLVM 23 shared
library. Set `CC` or `JIHOO_LLVM` to select a local installation.

```sh
./kernel/bench --check-only
./kernel/bench
CC="cc -march=native" ./kernel/bench
./kernel/bench --llvm
```

The [printer](../../kernel/native/Emit.lean) emits ordinary Jihoo
functions. To inspect the loops, use
`lake env lean --run native/Emit.lean` in `kernel/` after `lake build`.
The driver adds all 256 tables and links the resulting object with
[a C test](../../kernel/native/check.c). It checks each table against
an independent bit-by-bit oracle, plus the loop results for short and
odd lengths, full arrays, in-place updates and partial overlaps.
The reversible case checks each direction independently and then both
round trips on separate arrays. It also compares 340 overlapping layouts
in each direction with C at 65, 277 and 1,029 words, where stores can
affect later inputs. Disjoint arrays cover all 64 combinations of word
offsets within a 32-byte vector. The lengths exercise the switch to AVX
at 256 iterations on supported x86-64 hosts, the alignment threshold at
1,024 iterations and both packed and scalar remainders.

Each timing is the median of 11 measurements of 512 calls on the same
4,096-word arrays, alternating the order of Jihoo and
[handwritten C](../../kernel/native/reference.c). Both compilers use
`-O3` by default. Pass `-O2` to change both. Flags in `CC` affect the
C compiler alone. The ratio divides Jihoo time by C time. The first
four rows report time per output word. The final two alternate forward
and inverse calls and report time per transformation of three words in
place. The `routes` row keeps the offsets fixed. The `layouts` row
cycles through all 64 layouts with four round trips per layout in each
measurement. This measures reuse of compiled code on these loops.
It excludes proof checking, expression search, compilation and linking.
The test exercises the printer, ABI and machine code beyond the scope
of the proof.

## Guarantees and scope

- [Soundness and completeness](../../kernel/Kernel/Decision.lean).
  `check_iff` proves that `(check goal term).isOk` holds exactly when
  `HasType [] term goal` is derivable.
- [Substitution](../../kernel/Kernel/Typing.lean) and
  [preservation](../../kernel/Kernel/Preservation.lean). Substitution
  respects typing, and reduction keeps the original type.
- [Confluence](../../kernel/Kernel/Reduction.lean) and
  [normalization](../../kernel/Kernel/Model.lean). Every well-typed term
  in a well-formed context has a normal form. The
  [normalizer](../../kernel/Kernel/Normalize.lean) first tries a
  [single traversal](../../kernel/Kernel/Contract.lean) that reduces
  applications and projections exposed by substitution. At a direct
  projection it visits only the selected field. For a beta step it
  delays the argument until the bound variable is used and shares the
  result. Type checking still covers all fields and arguments.
  `Tm.fuse_steps` proves this traversal uses only the specified
  reductions. The erased evaluator performs the corresponding traversal
  on runtime terms.
  If work remains, each subsequent pass contracts the redexes present
  at its start. This strategy terminates and yields a unique normal form.
  The proof gives no time or memory bound.
- [Consistency](../../kernel/Kernel/Properties.lean). For every level
  `i`, no closed term inhabits `Π (A : U i). A`. The
  [public interface](../../kernel/Kernel.lean) proves that the checker
  rejects every candidate at this goal and that evaluation succeeds
  exactly on well-typed inputs.

The statements above concern Lean definitions on explicit term trees. They
do not cover a source parser, native machine code, Jihoo ownership or
slice bounds. The core has no first-class path type with prescribed
endpoints, general transport, univalence, inductive declarations or
recursion. [The Kan operations](kan.md) use a separate typed interface
in the same library. The [higher judgments](higher.md#validation-and-scope)
also have their own proof obligations. Both leave `Tm` unchanged.

## Measure proof checking

Run `lake exe measure` in `kernel/` for the
[native checker timings](../../kernel/Measure.lean). The executable
builds the input terms before starting the clock and checks every result.
It reports the median of seven batches, in nanoseconds per query.
It includes a transitivity proof, a path, a square, path composition,
word specialization and increasingly long chains of negations.
For the reversible examples it times inverse checks with three
strategies. The first stores tables, the second decodes each erased
result on demand, and the third uses full normalization.
A separate query checks the control predicate for the same flip and
uses the general inverse theorem for toggles. The timings
also cover compiling three outputs, checking two endpoints and
comparing a round trip with the identity. The latter two queries
use an already verified path, with and without stored results.

The [wide inputs](kan.md#splitting-input-bits) measure squares on
64 to 512 bits. They include two implementations of the same conditional
toggle. A negative case uses the first of 66 bits as a control. In the
ordinary enumeration order, the first disagreement occurs after
`2^65` inputs. The checker tests the candidate from a failed branch
before returning it as a counterexample.

The proof for an even-length chain uses reflexivity. The checker has to
compute the expression in the goal to accept it. The corresponding
execution query checks the same expression at the Boolean type and
evaluates its erasure. Two more examples build a function by doubling
an unknown function ten times. Expanding it would produce 1,024 calls.
One example discards it by projecting the other field of a pair. The
other passes it to a function that ignores its input. These measurements
exclude building the Lean project and replaying the proofs of the checker
itself.

## Recheck the proofs

`lake build` also checks [regressions and axiom dependencies](../../kernel/Tests.lean).
The [audit](../../kernel/Audit.lean) collects logical declarations from
the `Kernel`, `Word` and `Examples` modules, including private proofs.
It permits only `propext` and `Quot.sound` in their transitive dependencies.
Internal code generated by Lean for execution is outside this audit.
To replay the examples and their imports in a fresh Lean environment,
run `lake env leanchecker --fresh Examples` from `kernel/`.

For an independent check, run [`./replay`](../../kernel/replay) from
`kernel/`. It builds the tests, the [univalence certificate](higher.md#direct-kernel-certificate)
and a [native exporter](../../kernel/ProofExport.lean) using the pinned
toolchain. The exporter reads its output back to verify
that it contains every audited declaration. The script then passes the
same export to Lean and Nanoda.
[Nanoda's configuration](../../kernel/nanoda.json) enforces the same
axiom list. Both checkers ship with the pinned toolchain. The script
removes the temporary export on exit.
