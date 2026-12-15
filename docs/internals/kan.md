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
EOF_LEAN
```

```text
false
true
none
false
true
false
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
proves the condition for every dimension substitution. The last two
examples above check `~i` at `i = 1`, then reject `i ∧ ~i` on the
whole cube. Endpoint tests alone would miss the latter case.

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

Run `./kernel/replay` from the checkout root to recheck the model and
the examples with Lean and Nanoda.
