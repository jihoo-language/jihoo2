# Transport and composition in the groupoid model

A path of types can change a value. The [examples](../../kernel/Examples/Kan.lean)
include a loop from `Bool` to `Bool` whose transport swaps the two
Booleans. A second path takes `false` to `none` and `true` to `some ()`.
Composing the paths first negates the input, then changes its type.

From the checkout root, use the [kernel toolchain](dependent-kernel.md#try-a-proof).

```sh
cd kernel
lake build
lake env lean --stdin <<'EOF_LEAN'
import Examples
open Jihoo Jihoo.Kan Jihoo.Examples
#eval (Family.elements.transport notPath true : Bool)
#eval (Family.elements.transport (notPath.trans notPath) true : Bool)
#eval (Family.elements.transport changeType true : Option Unit)
#eval (Family.elements.transport changeType.reverse (some ()) : Bool)
#eval Guard.fixed (Dim.var 0) (Dim.var 0).rev
#eval Guard.fixed Dim.one ((Dim.var 0).meet (Dim.var 0).rev)
#eval (Kan.Route.verify Word.bits Word.bits flip flip).isOk
#eval (flipRoute.check no yes).isOk
#eval (flipRoute.compare (.refl _) Word.bits).isOk
#eval ((sampleRoute Dim.zero).trans flipRoute).check (Tm.dlam yes) no |>.isOk
#eval (Tube.assemble Word.bits bitPanels).isOk
#eval (Tube.check Word.bits [.onFace (Dim.var 0) flipRoute,
  .onFace (Dim.var 1) (.refl _)]).isOk
#eval (bitTube.run (Dim.single Dim.one) yes).toOption.map fun r => r.2.val == Tm.dlam yes
#eval (Paths.throughAlias.check yes no).isOk
#eval (Paths.forward.square Paths.byTable Paths.three Paths.three).isOk
#eval Paths.forward.compile.toOption.map fun g => g.z.mask.toNat
EOF_LEAN
```

```text
false
true
none
false
true
false
true
true
false
true
true
false
some true
true
true
some 120
```

## Where the computation comes from

The [core checker](dependent-kernel.md#when-transport-is-possible)
allows arbitrary lines in a universe. Some connect an inhabited type
to an empty one. Assigning transport to every such line would invalidate
the core's consistency argument.

The [Kan interface](../../kernel/Kernel/Kan.lean) lives in the same Lean
library. In its [spaces](../../kernel/Kernel/Kan/Space.lean), points are
objects of a groupoid and edges are invertible arrows. The universe
`Space.sets` has sets as points and explicit equivalences as edges.
`Space.codes El` uses a chosen collection of codes with decoding function
`El`. Equivalences include both functions and proofs of both inverse laws.

A [family](../../kernel/Kernel/Kan/Family.lean) over a space assigns a
set to each point and a function to each arrow. The functions preserve
identity and composition. Following a path and then its reverse restores
every input. The maps survive execution and the proofs are erased.

For a [dependent pair](../../kernel/Kernel/Kan/Dependent.lean), move its
first component and use the resulting edge in the total space to move
the second. For a dependent function, move the new argument backwards,
apply the original function, then move the result forwards. The theorem
`Family.funExt` characterizes equality of transported functions by their
action on related inputs.

## Paths, lifting and induction

A [cube](../../kernel/Kernel/Kan/Cube.lean) over coordinates `X` assigns
a point to each coordinate and an arrow to each segment. Composing
two consecutive segments gives the direct segment. A [path](../../kernel/Kernel/Kan/Path.lean)
is a cube over the core's De Morgan interval with both endpoints fixed.

`PathP A p a b` contains a section over the entire path with values
`a` and `b` at the ends. The theorem `PathP.exists_iff` characterizes
existence by the equation `A.transport p a = b`. The section is unique
because the fibers are sets. In particular, `liftedTrue` ends at
`false` and `wrong_true` rules out a lift ending at `true`.

`Space.J` implements path induction for set-valued motives on based
arrows. The only edge from reflexivity to a based arrow is that arrow
itself. Transporting the given base case along it gives the unique
section extending the base case, with the computation rule `J_refl`.

## Filling and composition

A [box](../../kernel/Kernel/Kan/Box.lean) specifies a bottom cube and a
list of walls. A wall gives a vertical path starting at each covered
point of the bottom. The walls must agree on their overlaps. Use the
first applicable wall at each point and the constant path elsewhere.
To connect any two points in the filling, travel back down the first
wall, across the bottom, and up the second wall.

`Box.hfill` constructs the whole filling. `Box.hcomp` takes its top.
Proofs recover the bottom and every vertical side and show that filling
commutes with reindexing. A section on the bottom also lifts through
the filling. The example `twoWalls` combines the negation loop at
`i = 0` and the change to an optional value at `i = 1`.

[Path composition](../../kernel/Kernel/Kan/Composition.lean) uses the
first path as bottom and the second as right wall. The left wall is
constant. The top is the composite. `Family.transport_trans` proves
that its transport performs the two actions in order.

[Generalized transport](../../kernel/Kernel/Kan/Transport.lean) through
a family of lines takes a face on which the whole vertical diagram
must be constant. On that face `Element.transp` preserves the input.
For a line sampled at `r ∧ j`, `Guard.fixed φ r` checks whether
`r` is zero wherever `φ = 1`. It tests a finite cover. `Guard.fixed_iff`
proves the condition for every dimension substitution. The two guard
examples above check `~i` at `i = 1`, then reject `i ∧ ~i` on the
whole cube. Endpoint tests alone would miss the latter case.

## Checking paths between core types

A [code](../../kernel/Kernel/Kan/Program.lean) names a checked type in
normal form. Its elements are the closed normal terms of that type.
They may still contain free dimensions. A program between codes is a
core function with a typing proof.

For a finite code, an enumeration includes a proof that every element
occurs in the list. The checker can visit the elements directly.
A successful visit proves the property for every element. Products
visit the second component for each first component and stop at the
first failure. Only an explicit call to `values` constructs the full
product list. The [Boolean enumeration](../../kernel/Word/Value.lean)
uses the canonicity theorem for Church Booleans. Enumerations extend to
[products](../../kernel/Kernel/Kan/Product.lean) and
[sections](../../kernel/Kernel/Kan/Lines.lean) by the canonical forms
of pairs and dimension abstractions.

[`Route.verify xs ys f g`](../../kernel/Kernel/Kan/Route.lean) checks
the types of both functions, then both round trips. The first failure
reports a typing error or the input and the incorrect answer.
[`checkEquiv_iff`](../../kernel/Kernel/Kan/Equivalence.lean) gives the
exact acceptance condition. Both composites must be convertible to
the input on **every** typed term, including terms that still reduce.
Normalization and confluence justify testing only normal inputs.
A pair of programs with inverse proofs can also be used directly,
without an enumeration.

* `p.lower` is an ordinary core function. Reversing a path selects its
  inverse and composition constructs a function in traversal order.
  `Route.execute_transport` relates the erased result to transport in
  `Code.family`. No path or inverse check is needed at runtime.
* `p.run t` checks and normalizes the input, then uses the verified
  action. `Route.run_eq` proves agreement with applying the lowered
  function. `Route.run_connects` identifies the result with the far
  endpoint of a dependent path.
* `p.check t u` decides whether the two terms are typed endpoints of
  a dependent path over `p`. Both must type check, even if a reduction
  would discard a bad argument.
* `p.compare q xs` decides whether a square relates the paths. It
  returns a distinguishing input with the two results on failure.

### Cancelling inverse programs

Composition keeps the path and simplifies its executable programs.
Suppose a path uses `f` with inverse `g`. If the next path runs `g`
or has `f` as its inverse, one of the two existing inverse proofs
already shows that the composite acts as the identity. Uniqueness
of typing gives equality of the endpoint codes. The checker also
omits identity programs on either side. `Route.run_trans` proves that
the resulting action still applies the programs in order.

A fingerprint computed from the component programs can rule out
syntactic equality. A match always requires a [structural comparison](../../kernel/Kernel/Kan/Syntax.lean)
of the actual terms, including type annotations and dimensions. The
comparison shares common subexpressions and skips identical subtrees.
It returns either an equality proof or a proof of inequality. A
mismatch leaves open the possibility that the programs have the same
action. The ordinary square checker can still prove that claim.

A [decoder](../../kernel/Kernel/Kan/Decoder.lean) proves that the
normal value can be recovered from its erasure. This lets the inverse
checker use the runtime evaluator on decoded types. If both programs
erase to the identity and both types have decoders, the round trips
follow from injectivity alone. No program applications are needed.

The [table implementation](../../kernel/Kernel/Kan/Table.lean) stores
the results of Boolean functions in pairs. Products delay each inner
table until its first lookup. This also lets an incorrect inverse on
a wide product fail without computing the remaining rows. Sections
reuse the table of their bodies. The checker reuses the
same table for both directions of an involution. Composition connects
the verified actions directly. Each action has a proof that the raw
application reduces to its answer. Confluence proves that changing the
evaluation strategy preserves the program. The full normalizer is
available even for types without tables or decoders.

The number of rows still grows exponentially in the number of input
bits. Tabulation is intended for small finite domains. A proof of the
inverse laws can bypass enumeration entirely.

In the [examples](../../kernel/Examples/Routes.lean), `flipRoute` maps
`no` to `yes`. Composing it with itself gives a path homotopic to the
identity. The type-changing `sampleRoute r` takes a Boolean line to
its value at `r`. Its inverse makes a constant line. The two endpoint
sampling functions are distinct normal forms, but the core path
`sweep_path` between them induces the square `sweep_square` between
their universe paths.

[Compiling a path on triples of Booleans](dependent-kernel.md#reversible-transformations)
gives three word operations that work on any number of bits in parallel.
The inverse path restores the original words.

## Comparing programs on a variable

A [symbolic input](../../kernel/Kernel/Kan/Probe.lean) is a well-typed
expression in one variable. Substituting any normal input must give
back that input by conversion. For a pair, the expression reconstructs
both fields from projections. For a bit, it presents the variable as
a function choosing between two alternatives. These expansions use
the canonical forms of closed values and add no conversion rule to
the core.

If the two programs have convertible results on this input,
`Probe.same_action` proves agreement on every normal input.
`Probe.restores` gives the corresponding rule for an inverse law.
The [wide examples](../../kernel/samples/wide.sexp) check a swap of
two halves using a symbolic input. Double negation and 32 simultaneous
conditional toggles applied twice use inverse cancellation. Each
square would require `2^64` rows by exhaustive testing.

The finite checker uses concrete rows for small tables. On a larger
domain it tests the first row before attempting symbolic conversion.
A symbolic mismatch alone cannot refute a claim.

Normalizing an open term can itself be expensive. Compositions and
pairs share the normal forms of their component functions, computed
only on demand. A cost estimate counts nested calls to unknown
functions along each output, since nested conditionals can duplicate
both branches. The checker skips the optional comparison when the
estimate is high. These choices affect performance only. Neither a
row estimate nor a cost estimate is evidence for a positive or
negative answer.

### Splitting input bits

Two implementations of a control predicate can have different syntax.
Even when they produce the same bit, applying both toggles can leave a
conditional in the open normal form. The [case checker](../../kernel/Kernel/Kan/Cases.lean)
compares output fields independently. For each differing field it looks
for an input projection at the head of a conditional and tries both
values of that bit. This can prove 32 independent conditional identities
with two cases each, without examining combinations of all the controls.

An input bit can appear under several ordinary and dimension binders.
Lifting the whole input under each binder for every occurrence would
revisit all the other fields. [Substitution](../../kernel/Kernel/Kan/Project.lean)
collects the projections on the way to the variable, selects the field
and then shifts its free indices. If the tuple is unknown, the remaining
projections stay in the term. `Field.substitute_steps` proves that
ordinary substitution reduces to this result.

`Splitter.covers` requires that at least one branch reconstructs each
possible input by conversion. Products refine one field while keeping
the other open. Lines split the body at a fresh dimension. A successful
check therefore proves agreement on every input. The search tries at
most four nested splits per output. If a branch remains open, its
choices suggest a concrete input. Only a failed run on that input
refutes the claim. If the input passes, complete enumeration remains
available. Both inverse checking and square checking use this procedure.

### Equivalences on arbitrary core types

[Explicit proofs by conversion](../../kernel/Kernel/Kan/Symbolic.lean)
require no enumeration. `ByConversion.sound` proves both inverse laws on
all typed inputs. `Expr.same_sound` gives a square from equality of the
two symbolic actions. The converse can fail. A conditional expression
on a free variable can be stuck even when its two branches compute
the same result on closed inputs.

The [dependent expansions](../../kernel/Kernel/Kan/Eta.lean) use a
function's domain and a pair's family from its checked normal type.
For a dependent pair, reconstructing both projections together keeps
the second component at the type selected by the first. For a line,
the checker reads the body at a fresh dimension and binds it again.
Checking only the two endpoints would not justify this step. See
[proofs on universes](path-files.md#checking-types-without-enumerating-them)
for a runnable example.

## Composing proofs without enumerating the inputs

[Product operations](../../kernel/Kernel/Kan/Parallel.lean) build
checked core programs for projections, pairing, swaps and regrouping.
`p.prod q` applies each route to its own component. The inverse laws
follow from the two component proofs, even if neither input type can
be enumerated. [Closed terms](../../kernel/Kernel/Closed.lean) can be
shared under new ordinary binders, so composing programs can reuse
their input syntax without traversing it to shift variable indices.

[`Word.checkToggle a f`](../../kernel/Word/Toggle.lean) checks that
`f` is a predicate on `a`. It produces the reversible transformation
`(x, b) ↦ (x, b XOR f(x))`. Its inverse is itself because the control
value `x` stays unchanged. In `retainType_action` the control includes
an arbitrary type from a universe. No list of types is required.

[`p.block n`](../../kernel/Kernel/Kan/Block.lean) applies a route
to a balanced product of `2^n` inputs. `Code.blockIso` proves that
forming a block and reading back its positions are two-sided inverses.
The [packed representation](../../kernel/Word/Block.lean) takes blocks
of Boolean triples to triples of words. `Circuit.transport64` shows
that the three bitwise expressions implement transport on the product
of 64 triples. `Circuit.run_packed` proves the converse direction from
any typed block. Neither theorem assumes the block came from a test
vector.

## Checking raw path expressions

Run [a path file](path-files.md) with `./kernel/route` to check paths,
compute values and generate Jihoo source.

[Path expressions](../../kernel/Word/PathExpr.lean) need no embedded
Lean proofs. The inputs are raw core terms, dimensions, and finite
domain descriptions built from `bit`, `prod` and `lines`. The
[examples](../../kernel/Examples/PathExpr.lean) use only this syntax.

* `refl`, `swap` and `assoc` accept raw type terms. `toggle` takes a
  raw type and a predicate on it. `iso` checks inverse programs by
  conversion on arbitrary types. `ua` takes finite domains and can
  continue with a complete comparison when conversion is inconclusive.
* `trans` checks that the normalized middle types coincide.
  `reverse`, `prod` and `block` reuse the component proofs.
* [`Expr.infer`](../../kernel/Word/PathCheck.lean) returns the two
  normalized types and a checked route. `infer_eq` proves equivalence
  with the declarative rules `Derives`. Failures identify the position
  within the expression, including a mismatch of intermediate types.
* [`Expr.run`](../../kernel/Word/PathRun.lean) checks a raw input and
  returns the destination type and value. `Expr.check` verifies a
  proposed pair of endpoints. `Expr.square` compares paths between two
  specified finite domains. `Expr.compile` specializes loops on triples,
  with `compile_correct` relating a successful result to transport on
  three 64-bit words.
* [`Walls.infer`](../../kernel/Word/PathTube.lean) checks a list of
  guards and expressions against a common finite source, including
  agreement on overlaps. `Walls.run` computes a missing face at a
  supplied substitution.

## Sharing named paths

An expression can refer to the index of an earlier definition.
[`Scope.define`](../../kernel/Word/PathShare.lean) checks the expression
and appends the result to an array. An out-of-range index fails.
`Scope.Realizes.expand` proves that lookup and rechecking an expanded
expression give the same result, including errors. `Scope.load_correct`
establishes this invariant for a sequence of checked definitions.
Expansion is used in the specification only.

A definition can also share results when it runs. The checker recognizes
finite domains from normalized types and checks that the reconstructed
code is equal to the original. Tables for both directions are delayed
until use. Unrecognized types use the original function. The theorem
`Checked.share_eq` proves that this preserves the entire checked path.

For a stress test, `Examples.Paths.powers n` starts with negation and
composes each new path from two references to the last. The expanded
program has `2^n` applications, but the first double negation cancels.
`Examples.Paths.rotations n` builds separate sequences of rotations and
their inverses. A rotation of three elements has order three, so neither
sequence becomes the identity by repeated squaring. The final comparison
recognizes the common structure of the two independently built programs.
Run `lake exe measure` from `kernel/` to time both cases.

## Checking guarded walls

A [panel](../../kernel/Kernel/Kan/Panel.lean) contains a guard, a
target code and a checked route from the common source to that target.
The guard varies with the ambient dimensions. The route is fixed.
Each panel uses the canonical ray for its action. `Panel.represents`
proves that this representative is homotopic to the supplied path.

[`Tube.check`](../../kernel/Kernel/Kan/Tube.lean) decides compatibility
for a constant cap. For each pair of panels it computes the faces of
the meet of their guards. An empty list means there is no overlap.
Otherwise the target codes must agree and the actions must coincide
on every element of the source. A conflict reports both zero-based
indices, a face witnessing the intersection and either the two types
or a distinguishing input with its two results.

For a source without an enumeration, `Tube.symbolic` checks the
same unordered pairs. On each nonempty overlap, `Panel.Converts`
requires equal targets and convertible actions at the symbolic input.
`Tube.compatible` proves that this stronger check suffices to build
the box. `Walls.runOpen_eq` specifies the type and result of the
[corresponding file command](path-files.md#transport-and-filling).
An inconclusive proof reports the indices and the face without
claiming to have found a distinguishing input.

`Tube.assemble` returns a system that supplies a `Box` and its filling.
`Tube.run` checks the input and returns the target type together with
a typed normal value. Restricting the guards first is equivalent to
restricting the result. Reordering the panels leaves the answer unchanged.

In `bitTube`, the wall at `i = 0` flips a Boolean and the wall at
`i = 1` returns a constant Boolean line. Elsewhere the cap is unchanged.
By contrast, the two guards `i = 1` and `j = 1` overlap. Putting the
flip on the former and identity on the latter fails at `i = j = 1`.

## Univalence and scope

[Endpoint-fixed homotopy](../../kernel/Kernel/Kan/Homotopy.lean) means
that two paths bound a square with constant vertical sides. The proof
of `Path.homotopic_iff` constructs such a square exactly when the two
arrows agree. Associativity, the unit laws and inverse cancellation
follow up to these squares.

`Path.univalence` gives an isomorphism between paths modulo those
squares in the universe of sets and equivalences of the decoded sets.
The inverse constructs a path. The computation rule `ua_beta` applies
its forward function. The loop `notPath` cannot be homotopic to
reflexivity because the two actions disagree on `true`.

This is a groupoid model with set-valued families. Higher paths between
arrows carry no further independent data. It does not model arbitrary
higher homotopy types. The Lean types express the formation rules of
this extension. The syntax and conversion rules of the original
`Tm` checker are unchanged. Its dimension-erasure theorem applies to
core terms. Erasing every universe path in this model would give the
wrong answer for the negation loop.

For paths with higher structure, see the separate
[higher checker](higher.md). Its univalence theorem works directly
with path types and contractible fibers. The
[circle and sphere example](../../kernel/samples/circle.sexp)
uses a loop of equivalences with a nonconstant action.

Run `./kernel/replay` from the checkout root to recheck the model and
the examples with Lean and Nanoda.
