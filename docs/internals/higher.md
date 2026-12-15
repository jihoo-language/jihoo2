# Univalence and higher inductive types

A loop of types can act on data. A loop of such loops can carry
information too. The [circle and sphere example](../../kernel/samples/circle.sexp)
uses the first observation to distinguish the generating circle loop
from a constant path, then the second to distinguish the generating
sphere surface from a constant square.

Use `./kernel/higher` from the checkout root with the
[pinned Lean toolchain](dependent-kernel.md#try-a-proof). The wrapper
builds a standalone executable. Its input is a sequence of S-expressions.
Ordinary `.jh` programs and the Jihoo compiler have no dependency on it.

## Try a proof

```sh
./kernel/higher <<'EOF_HIGHER'
(use univalence)
(data Circle (base) (loop (i base base)))
(def reflect (-> Circle Circle)
  (lam x (elim Circle (z Circle) x
    (base base) (loop i (loop (rev i))))))
(def twice (pi (x Circle) (Path Circle (reflect (reflect x)) x))
  (lam x (elim Circle (z (Path Circle (reflect (reflect z)) z)) x
    (base (line j base)) (loop i (line j (loop i))))))
(def mirror (Path (U 0) Circle Circle)
  ((@ ua 0) Circle Circle
    ((@ isoToEquiv 0 0) Circle Circle reflect reflect twice twice)))
(same (Path Circle base base)
  (line i (transport mirror (loop i))) (line i (loop (rev i))))
(check (IsEquiv (Path (U 0) Circle Circle) (Equiv Circle Circle)
         ((@ pathToEquiv 0) Circle Circle))
       ((@ univalenceProof 0) Circle Circle))
EOF_HIGHER
```

Both `same` and `check` print `ok`. The first checks how transport acts on the
**whole** generating loop. Replacing `(loop (rev i))` on the last side
of `same` by `(loop i)` fails, even though the endpoints still agree.
The second specializes the general univalence theorem to the circle.

Files on one command line share a session in order. Use `-` for standard
input. The driver reads all inputs successfully before printing any
values or generated code. A line comment begins with `--`. Errors report
the file and the one-based form number for a failed command.

| Command | Meaning |
| --- | --- |
| `(use univalence)` | Check the [univalence library](../../kernel/lib/Univalence.sexp). |
| `(use equivalences)` | Load univalence and check [equivalence induction](../../kernel/lib/Induction.sexp), its [computation law and composition](../../kernel/lib/Equivalences.sexp). |
| `(use fibers)` | Load univalence and check [maps of families and paths over ua](../../kernel/lib/Fibers.sexp). |
| `(use structures)` | Load fibers and equivalence induction and check [structure identity](../../kernel/lib/Structures.sexp). |
| `(use hits)` | Check [propositional truncation, pushouts and hubs with spokes](../../kernel/lib/HIT.sexp). |
| `(use sets)` | Check [set truncation and set quotients](../../kernel/lib/Sets.sexp). |
| `(use naturals)` | Load sets and check [natural numbers and their path codes](../../kernel/lib/Naturals.sexp). |
| `(use bags)` | Load sets and univalence and check [finite multisets and their folds](../../kernel/lib/Bags.sexp). |
| `(use universal)` | Load univalence, hits and sets and check their [mapping properties](../../kernel/lib/Universal.sexp). |
| `(def name A t)` | Check the type `A` and then the definition `t`. |
| `(def (name l m) A t)` | Abstract over two universe levels. Use `(@ name 0 1)` to instantiate them. |
| `(data D ...)` | Declare a closed type with cubical cells. |
| `(hit D (parameters ...) ...)` | Declare an inductive family with fields and cubical boundaries. |
| `(check A t)` | Check `t` against `A`. |
| `(same A x y)` | Check both terms against `A` and prove conversion. |
| `(eval A t)` | Check the term and print its weak head form. Subterms can still contain redexes. |
| `(emit Bit p)` | Specialize a universe loop on triples of bits to two Jihoo functions. |

Definitions are transparent and can use only prior names. A library
is checked once per session. Its declarations use the same rules as
user definitions. The language has no postulate command.

## What univalence means here

For every level `l` and types `A B : U l`, the library constructs

```text
Equiv (Path (U l) A B) (Equiv A B)
```

The forward map `pathToEquiv` sends a path to transport. The type
`Equiv A B` pairs a function `f` with `IsEquiv A B f`. For every `y : B`
this gives a center of the fiber of `f` at `y` and a path from that
center to every point in the fiber. A fiber point is a pair of an
`x : A` and a path from `f x` to `y`. The same definition is used for
the outer equivalence. There is no enumeration, quotient by homotopy
or restriction to sets in the theorem.

The [proof terms](../../kernel/lib/Univalence.sexp) take the following steps.

1. Construct the equivalence structure of transport by moving the
   identity equivalence along the remaining segments of a path.
2. Define the reverse map `ua` by gluing the two types to `B`. The map
   on the first face is the supplied equivalence, and on the other
   face it is the identity of `B`.
3. Prove `uaBeta`. Crossing the two faces leaves a transport in the
   constant type `B`. Varying its extent gives a path to the forward
   function applied to the input. This distinction matters for an
   abstract `B`.
4. Construct `uaEta` by a square of types with an additional Glue face
   carrying the remaining segment. Use contractibility of the fibers
   to lift the computation law to equality of equivalences in `uaSection`.
5. Turn the two inverse homotopies into contractible fibers using
   `isoToEquiv`. The projection `univalenceProof` certifies precisely
   `IsEquiv` of `pathToEquiv`.

This follows the cubical approach to
[Glue and univalence](https://arxiv.org/abs/1611.02108). The
[Cubical Agda univalence development](https://agda.github.io/cubical/Cubical.Foundations.Univalence.html)
and its [conversion from isomorphisms](https://agda.github.io/cubical/Cubical.Foundations.Isomorphism.html)
give related constructions. `./kernel/higher` uses the definitions in
this repository and can check them without Agda.

### Direct kernel certificate

The [Lean theorem](../../kernel/Examples/Univalence.lean)
`Jihoo.Examples.Higher.univalence` states the result for every
universe level. A single definition in a valid world without inductive
declarations inhabits the equivalence type. Its forward action is
well typed and converts to transport at every level. The
[statement of the type and action](../../kernel/Kernel/Higher/Univalence.lean)
is written directly in the higher syntax, independently of the
library input.

The [quotation procedure](../../kernel/Audit/Quote.lean) supplies a
list of ordinary definitions ending at `univalence`. Starting from
the empty world, Lean's kernel reduces the checker on this list with
`decide +kernel`. It also checks the declared type and exposes the
forward map. The [specialization proof](../../kernel/Kernel/Higher/Specialization.lean)
shows that substituting levels commutes with weakening, term
substitution and the head computations used here. This is how one
calculation yields a theorem quantified over levels. No native
evaluation result is trusted by the certificate.

Run `./kernel/replay` to export this theorem and its dependencies and
verify them with both Lean and Nanoda. The regular `higher` executable
does not build this certificate. Its checks use the compiled definitions
of the same typing and conversion procedures.

## Using univalence

`(use equivalences)` adds the following results.

- `uaEquiv` packages `ua` itself as an equivalence. Its forward map
  sends equivalences to paths, with `pathToEquiv` as an inverse.
- `transportExt` turns pointwise agreement of the transport maps
  of two paths into a path between the paths. `uaId` and `uaCompose`
  use this principle for the identity and composition laws. These
  laws are paths, so their proofs can themselves occur in higher cells.
- `targetsContr` contracts the space of pairs of a type `B` and an
  equivalence `A ≃ B` to `(A, idEquiv A)`, for fixed `A`.
  Given a family `P B e`, `equivJ` uses this contraction to transport
  a proof at the identity to any `e`. `equivJBeta` identifies the result
  at the identity with the original proof.

The [equivalence example](../../kernel/samples/equivalences.sexp)
uses `equivJ` to reindex a dependent sum. Given `e : A ≃ B` and
`C : B → U m`, it constructs an equivalence between
`Σ (x : A), C (e x)` and `Σ (y : B), C y`. The only case that needs
a construction is the identity, where the two sums are the same.
The example also checks that reflecting the circle twice determines
a path of types equal to the constant path.

## Paths of data and operations

Suppose `e : Equiv A B`, `x : A` and `y : B`. The theorem `uaPaths`
in `(use fibers)` supplies an equivalence

```text
PathP (λ i → ua e i) x y   ≃   Path B (e x) y
```

Here `e x` abbreviates `((fst e) x)`. The forward map `uaProject`
uses `unglue` at each coordinate. The reverse map `uaLine` glues the
path on the right along its two endpoints. The two inverse laws are
`uaProjectBeta` and `uaProjectEta`. Similarly, given endomorphisms
`f` of `A` and `g` of `B` and a path from `e (f x)` to `g (e x)` for
every `x`, `uaEndo` lifts the operations along `ua e`.

The proof uses a general result about families. For `P Q` over a type
`X` and maps `f x : P x → Q x`, consider the map
`(x, u) ↦ (x, f x u)` between the dependent sums. The theorem
`fiberwise` proves that if this map is an equivalence, so is every
`f x`. A fiber of `f x` is a retract of the corresponding fiber of
the total map. The retraction transports the reflexive witness along
a path of pairs. In particular, if both sums are contractible, any
such family of maps gives a family of equivalences.

### Structure identity

`(use structures)` handles structures of the form `(X, u)` with
`u : S X`. A structured equivalence consists of an equivalence of
carriers and evidence `R X Y e u v` that it preserves the structure.
The criterion `Standard` requires that for each fixed `X, u` the
space of pairs `(v, proof of R X X id u v)` is contractible.
Equivalence induction extends this property to any `Y, e`.
The result `structuredTargets` contracts the total space of target
structures and structured equivalences from a fixed source.

Given this criterion, `structureIdentity` proves that any uniform
construction of a path from a structured equivalence is an equivalence.
The other total space used in the proof consists of paths starting at
a fixed structure. It contracts by taking initial segments.

For example, an `Algebra` for inputs in `A` has a carrier `X`, a seed
in `X` and a step function `A → X → X`. The theorem `algebraIdentity`
gives an equivalence from seed- and step-preserving equivalences to
paths of algebras. Its forward map uses `ua`, `uaLine` and `uaEndo`.
Two examples exercise different parts of this construction.

- The [histogram client](../../kernel/samples/histogram.sexp) starts
  at the seed and applies three steps. Its path goes from a multiset
  to a pair of counters. Projecting the carrier path gives the original
  univalence path. Projecting the result throughout gives the constant
  path at the computed histogram.
- On [the circle](../../kernel/samples/circle.sexp) take a seed at
  the base point and a constant operation returning that same point.
  Two paths of this algebra have identical carrier paths. In one,
  preservation of the seed traces the generating loop. Following
  preservation of the operation backwards and then that of the
  seed forwards distinguishes the paths by their action on a bit.
  `distinctAlgebraPaths` maps any proposed equality to `Empty`.

## Terms and dimensions

Term and dimension binders have independent scopes. `(U l)` lives in
`(U (+ l 1))`. A level is a natural number, a declared parameter,
`(max l m)` or `(+ l n)` for a natural `n`. The
[level checker](../../kernel/Kernel/Higher/Level.lean) proves its
comparison correct for every assignment of the parameters. Universe
levels must agree when types are compared.

| Term | Meaning |
| --- | --- |
| `(pi (x A) (y B) C)`, `(-> A B C)` | Dependent and ordinary function types. |
| `(lam x y t)`, `(f x y)` | Abstraction and application. |
| `(sigma (x A) B)`, `(pair x y)`, `(fst t)`, `(snd t)` | Dependent pairs and projections. |
| `(ann A t)` | Give a checking form such as a lambda a type when inference needs one. |
| `(Path A x y)`, `(PathP i A x y)` | A path in `A` or a dependent path over `i ↦ A`. |
| `(line i j b)`, `(at p i j)` | Nested path abstraction and application. |
| `(with (local i j) body t)` | Expand `(local r s)` in `t` by dimension substitution with scope preserved. |
| `(Contr A)`, `(Fiber A B f y)` | Contractibility and a homotopy fiber. |
| `(IsEquiv A B f)`, `(Equiv A B)` | The fiber property and the type of equivalences. |

Coordinates use `0`, `1`, bound names, `(rev i)`, `(meet i j)` and
`(join i j)`. In the [De Morgan interval](https://agda.readthedocs.io/en/latest/language/cubical.html)
the expression `(join i (rev i))` is one at either endpoint and can
still depend on `i`. Testing only vertices would identify unrelated paths.

## Transport, composition and Glue

`(transport p x)` moves `x` from the left type of `p` to the right one.
In `(transp i A r x)` the family `A` may depend on `i`. On each face
where the extent `r` is one, `A` must be constant along the **free**
`i`. At extent one transport returns its input.

```text
(hcomp A i ((r u) (s v)) x)
(hfill A i ((r u) (s v)) x t)
(comp  i A ((r u) (s v)) x)
(fill  i A ((r u) (s v)) x t)
```

The cap `x` lies at zero. A wall `(r u)` supplies a section `u` along
`i` wherever `r` is one. The guards use the outer dimensions. All
intersections must agree and the bottom of each wall must agree with
the cap. The empty wall list is `()`. Composition takes the lid at
one, while filling accepts a coordinate `t`. The last two operations
also bind `i` in the type. The checker implements dependent composition
by transporting sections over the remaining interval before composing
in the target.

```text
(Glue B (r A e) (s C f))
(glue b (r x) (s y))
(unglue (Glue B (r A e) (s C f)) z)
```

Each patch supplies a type and an equivalence to `B` in the same
universe. The partial values must cover exactly the inhabited faces
of the patches. They may be reordered or given on a different cover.
Their images must agree with `b`. They must also agree **before**
mapping on their common face. `unglue` projects to the base. A
composition in a universe also admits `glue` and `unglue`, with
backward transport along each wall as its map to the base.

A guard can have no inhabited faces and still differ from zero as
an interval expression. For example, `(meet i (rev i))` cannot be one.
A wall or type patch with this guard can be written as
`((meet i (rev i)))` without a body. It still contributes to the
extent of the type or composition. Conversion checks exact equality
of those extents and compares values on every intersection.
The [system lemmas](../../kernel/Kernel/Higher/Systems.lean) prove
that splitting guards preserves the extent and that the coverage
test for `glue` holds under all substitutions. See
[examples with empty, overlapping and reordered faces](../../kernel/samples/families.sexp).

The [box operations](../../kernel/Kernel/Higher/GlueOps.lean) track
which faces stay active across an entire transport, extend a partial
lift using the contraction of a fiber and correct the result along
the fiber paths. `Dim.throughout_iff` proves the test for a persistent
face after arbitrary outer substitutions. See the
[Glue round trip](../../kernel/samples/glue.sexp) and
[composition examples](../../kernel/samples/families.sexp), including
`transportCompose` and computations on dependent functions, pairs
and paths.

## Higher inductive declarations

Use `data` for a collection of points and higher cells. Each
`(i lo hi)` adds a dimension, with a lower and an upper face.
Boundaries may refer to earlier constructors applied to dimension
expressions. For example, the square of a torus has varying edges.

```text
(data Torus
  (origin)
  (east (i origin origin))
  (north (j origin origin))
  (tile (i (north j) (north j)) (j (east i) (east i))))
```

`(elim Torus (z P) t (origin a) (east i b) (north j c) (tile i j d))`
eliminates `t` into the family `z ↦ P`. Every method is checked at a
generic constructor and against the earlier methods on all its
faces. See the [sphere, torus and three-dimensional cell](../../kernel/samples/surfaces.sexp).

Use `hit` for parameters, dependent fields and recursion. For example,
this declaration freely joins every pair of points by a path.

```text
(hit (Trunc l) ((A (U l)))
  (inc ((a A)))
  (squash ((x self) (y self)) (i x y)))
```

Here `((@ Trunc 0) Bit)` is the type, `((@ inc 0) Bit off)` a point
and `((@ squash 0) Bit x y i)` a point on a path. Constructor
applications outside a declaration supply all universe arguments,
parameters, fields and coordinates in that order. The family level
is the maximum of zero and the universe levels of the ordinary field
types and recursive function domains. The parameter types may live
higher.

A constructor first takes ordinary fields. Their types can mention
the parameters and earlier ordinary fields. The checker forms these
types before adding the new declaration to the world. Then come
recursive points of type `self` and optionally paths of type
`(Path self x y)` between earlier recursive points. A final group of
fields may have the form `(f (-> D self))`. Each domain `D` can depend
on the parameters and ordinary fields. No recursive input is in scope
when `D` is checked. For example, a node in a W-type has a family
of children whose domain depends on its label.

```text
(hit (W l m) ((A (U l)) (B (-> A (U m))))
  (sup ((a A) (children (-> (B a) self)))))
```

A boundary can select a recursive point, apply a recursive path to
a coordinate, apply a recursive function to an ordinary argument or
use an earlier constructor. In the last case parameters are implicit.
The point arguments of a constructor may themselves be boundaries.
For example, with a binary constructor `node`, one can give an
associativity path the faces `(node (node x y) z)` and
`(node x (node y z))`. A recursive path or function argument must
select a matching input. The checker tracks the point endpoints of
each path and compares branch domains after substituting the ordinary
arguments.

Recursive paths can express set truncation.

```text
(hit (SetTrunc l) ((A (U l)))
  (embed ((a A)))
  (unique ((x self) (y self) (p (Path self x y)) (q (Path self x y)))
    (i (at p j) (at q j)) (j x y)))
```

The `unique` constructor supplies a square between parallel paths.
This leaves the distinction between points intact. In the
[quotient example](../../kernel/samples/quotient.sexp), the two
classes distinguished by the first bit remain distinct. The file
also displays the square between the image of the circle generator
and the constant path in the set truncation.

Use `ind` with an explicit family application. Give one method per
constructor in declaration order. The method binders are its fields,
one induction hypothesis per recursive input, and its dimensions.
A path input gets a dependent path between the corresponding point
hypotheses. A function `f : D → self` gets a hypothesis of type
`(x : D) → P (f x)` for motive `P`. This excerpt from [the library](../../kernel/lib/Sets.sexp)
takes `set` to be a proof that every two parallel paths in `B` agree.

```text
(ind ((@ SetTrunc l) A) (w B) z
  (embed a (f a))
  (unique x y p q u v r s i j (at (set u v r s) i j)))
```

The [signature checker](../../kernel/Kernel/Higher/Declaration.lean)
checks the entire intersection of any two faces. Transport carries
later fields over the paths of earlier ones. A path constructor also
needs a correction along its faces. Elimination on a formal composition
uses dependent composition in the motive. These operations follow the
approach to [higher inductive types in cubical type theory](https://arxiv.org/abs/1802.01170).
The syntax supports finitely many constructors with complete cubical
boundaries. Indexed families, mutual induction and unrestricted
recursive field types are outside this fragment.

## Examples to explore

Run each file separately so it can choose its own names.

```sh
./kernel/higher kernel/samples/circle.sexp
./kernel/higher kernel/samples/equivalences.sexp
./kernel/higher kernel/samples/winding.sexp
./kernel/higher kernel/samples/hubs.sexp
./kernel/higher kernel/samples/pushout.sexp
./kernel/higher kernel/samples/truncation.sexp
./kernel/higher kernel/samples/quotient.sexp
./kernel/higher kernel/samples/histogram.sexp
```

- [Circle and sphere](../../kernel/samples/circle.sexp). Transporting
  a bit around the circle negates it. Contracting this loop would give
  an element of `Empty`. The family `bundle` on the sphere uses a loop
  of circle equivalences. The proof `surfaceNontrivial` turns any
  contraction of the generating square into a contraction of the circle
  loop. These are functions into `Empty`, so the argument does not rely
  on a failed conversion test.
- [Winding numbers](../../kernel/samples/winding.sexp). Use univalence
  with integer successor to construct the universal cover of the circle.
  Compute the winding number by lifting a loop from zero. The inverse
  iterates the circle generator or its reverse. The file proves both
  inverse homotopies, contractibility of the total space and
  `Ω S¹ ≃ ℤ`. The theorem `loopSet` obtains sethood by transporting
  it from the integers. Taking the set truncation gives
  `π₁(S¹) ≃ ℤ`, and `productLaw` sends concatenation to addition.
- [Pushouts](../../kernel/samples/pushout.sexp). A span from two points
  to two singletons presents the suspension of the two points. Two
  maps and inverse homotopies give an equivalence with the circle.
  Transport along the resulting universe path sends one of the two
  meridians to the circle generator.
- [Propositional truncation](../../kernel/samples/truncation.sexp).
  `indTrunc` eliminates into any proposition-valued family. The path
  case transports both induction hypotheses to a common fiber.
- [Sets and quotients](../../kernel/samples/quotient.sexp). Prove that
  `Bit` is a set by encoding its paths with `isSetByCodes`. Group
  pairs of bits by their first component. The quotient is equivalent
  to `Bit`, and univalence turns this classification into a computable
  type path.
- [Histograms](../../kernel/samples/histogram.sexp). A finite multiset
  has constructors for the empty multiset and insertion. A path swaps
  adjacent insertions, and a square identifies parallel paths. The
  example proves `Bag Bit ≃ ℕ × ℕ`. Transport along the corresponding
  universe path counts the two kinds of bits. Transport back puts
  all the `off` bits first. The proof `recover` relates this canonical
  order to the input by a path, using one swap per crossed element.
- [Hubs and spokes](../../kernel/samples/hubs.sexp). For each
  `f : S → Hubs S A` there is a hub and a path from the hub to
  `f t` for every `t : S`. With `S` the circle, the file proves
  `Hubs Circle A ≃ SetTrunc A`. It checks transport both ways and
  computes how the entire family of spokes around a circle maps
  to a square of the set truncation.
- [Branching recursion](../../kernel/samples/branches.sexp).
  Give a W-type leaves and unary nodes by choosing the domains
  of their branches to be empty and singleton types. A dependent
  induction proves that copying a tree gives a path to the original.
  Another example uses a function application as a path endpoint.
- [Fields and recursion](../../kernel/samples/fields.sexp). A square
  carries a dependent pair of fields. A recursive tree has a path
  swapping the children of a node. A fold supplies a commutativity
  proof to account for that path. The final example rebuilds a square
  whose boundary nests constructors, branch applications and a
  recursive path.

The [universal properties](../../kernel/lib/Universal.sexp) are
equivalences of mapping types. Functions from a pushout correspond
to a pair of maps and paths on the shared source. Maps from `Trunc`
into a proposition and from `SetTrunc` into a set correspond to maps
from the original type. Maps from `SetQuot` into a set correspond
to functions together with proofs that they respect the relation.

A fold on `Bag A` with values in a set `B` takes a seed `e : B` and
an action `step : A → B → B`. The proof of `Commutes` must show that
`step a (step b x)` equals `step b (step a x)`. The theorem
`bagUniversal` proves contractibility of the type of folds paired with
their equations at the empty multiset and each insertion. Its center
is the recursive implementation `foldBag`.

For `Hubs S A` the target `B` must be `S`-local, meaning that the
constant function map `B → (S → B)` is an equivalence. The proof
`hubsUniversal` identifies functions from `Hubs S A` to `B` with
functions from `A` to `B`. Unique extension follows by lifting a path
of functions to a path of cones. Given a point of `S`, `hubsLocal`
shows that `Hubs S A` is itself `S`-local.

## Generating Jihoo code

The [specialization example](../../kernel/samples/specialize.sexp)
sends the circle generator to the composite of two universe paths.
The first rotates three bits and the second flips the third bit if
the other two are both set.

```sh
./dev
./kernel/higher kernel/samples/specialize.sexp > out/higher-words.jh
out/dev-jihoo emit-obj -O3 --release --lib out/higher-words.jh -o out/higher-words.o
./kernel/bench
```

The final `(emit Bit journey)` requires a `data` type with exactly
two points in zero, one order. The path must be a universe loop on
`(sigma (x Bit) (y Bit) Bit)`. The
[specializer](../../kernel/Word/Higher.lean) checks transport on all
eight inputs in both directions. Every output projection must reduce
to a bit. It synthesizes bitwise expressions, checks both inverse
laws and writes Jihoo source to standard output. Other results go to
standard error. Only one `emit` is allowed per session.

Each iteration reads three `u64` words and writes `(y,z,x ^ (y & z))`
in the forward direction. No proof search, type metadata or path
traversal runs in the generated loop. Use disjoint writable arrays
and the [same ABI as the route driver](path-files.md#generating-native-code).
The benchmark compares the generated source with the finite route,
then tests and times the compiled object against C. The `routes` and
`layouts` rows time one direction per triple of words, averaged over
forward and inverse calls. `--check-only` skips timing.

`Bits.Action.bit` proves the three observations at every position
of words of any width. `Bits.invert` lifts the checked inverse
equations to those words. The proof stops at the expression trees.
It does not cover printing, pointer aliasing, the Jihoo compiler or
machine execution. General higher paths can affect computation, so
this specializer only removes them after checking the finite action.

## Measuring proof checking

Run the following from the checkout root.

```sh
(cd kernel && lake exe measure higher)
(cd kernel && lake exe measure higher samples/hubs.sexp samples/equivalences.sexp)
```

The first row of the default run times the compiled certificate
checker on the already quoted definitions through `univalence`.
It excludes Lean's kernel replay. Each source query starts from an
empty theory and includes any libraries loaded by the input. For these
queries the [timing driver](../../kernel/Measure.lean) reports two
medians over seven batches. The first
[rechecks the explicit terms](../../kernel/Driver/Higher/Recheck.lean)
in declaration order. It checks each goal, reruns each evaluation and
checks its recorded result. For `emit`, it checks the sixteen equations.
The second reads the source string and runs the driver, including
name resolution, library parsing and any requested code generation.
File IO, command startup, building the executable, Agda and native
execution of generated code are outside these timings.

The [conversion checker](../../kernel/Kernel/Higher/Compare.lean)
first tries to compare related applications, projections and path
applications without expanding their shared computations. It checks
the endpoints as well as the coordinate of a path application.
Failure of that attempt resumes ordinary head reduction on the
original terms. The computation law for `equivJ` exercises this
case with two presentations of the same identity equivalence.
For path eta under several binders the checker finds the original
path application inside the term, verifies both projections of a
pair and checks that removing a binder cannot capture a variable.

## Validation and scope

```sh
./kernel/replay
./kernel/replay-higher
```

The first command tests the Lean project and rechecks its exported
logical declarations with Lean and Nanoda. It needs the pinned Lean
toolchain. The second command additionally needs `agda` on `PATH`
and was tested with Agda 2.8.0. It checks every higher example
separately using `--cubical --safe --no-libraries --warning=error`.
Only Agda builtins are imported. To inspect a single translation,
use the filename `Replay.agda` for the generated module.

```sh
mkdir -p out/replay
./kernel/higher --agda kernel/samples/circle.sexp > out/replay/Replay.agda
(cd out/replay && agda --cubical --safe --no-libraries --warning=error Replay.agda)
```

The [exporter](../../kernel/Driver/Higher/Agda.lean) uses generated
identifiers, emits inductive declarations and dependent eliminators,
and checks each `same` or `eval` result as a path witnessed by a
constant line. For `emit` it includes the sixteen observations. This
independent check covers the translated examples. There is no proof
that the text reader or translation preserves all programs.

The [higher checker](../../kernel/Kernel/Higher.lean) returns Lean
derivations of the [typing and boundary judgments](../../kernel/Kernel/Higher/Rules.lean)
and [computation rules](../../kernel/Kernel/Higher/Reduction.lean).
The [closed-cell theorem](../../kernel/Kernel/Higher/Cell.lean)
proves confluence of face selection after dimension substitutions.
[Structural descent](../../kernel/Kernel/Higher/Descent.lean) proves
well-foundedness of boundary and recursive-input steps for registered
signatures. The proof assigns weight `B^k` to a constructor with
tag `k`. The base `B` exceeds the number of constructor applications
in any one of its type's boundaries. Only the heaviest chain of recursive
inputs counts towards the rank. Each face can duplicate inputs and
nest earlier constructors while strictly decreasing this rank.

The default budgets are 256 levels of term nesting and
512 levels of reduction and conversion depth. Exhaustion and
unsupported conversions are inconclusive.

The [core checker](dependent-kernel.md) and the
[groupoid model](kan.md#univalence-and-scope) remain separate.
The core normalization, completeness, consistency and erasure
theorems concern `Tm`. The univalence result here is an object-language
proof for arbitrary fibrant types in the higher syntax. A general
metatheory of normalization, confluence, consistency and completeness
for these extended rules remains open in this project.
