# Formal verification-driven development (FVDD)

In jihoo2, we start with a property, write down its assumptions and build
a proof that we can check again whenever the implementation changes. Our
first application is [certified slice access](../language/extents.md).

Consider a matrix stored in a flat slice of length `rows * cols`. If
`i < rows` and `j < cols`, reading one element at `i * cols + j` requires
the following bound over natural numbers.

```text
i * cols + j + 1 ≤ rows * cols
```

A [small kernel written in Jihoo](../../compiler/fvdd/kernel.jh) checks
the proof. Lean verifies the kernel's rules and checks that the
[index calculation](../../proofs/Cell.lean) in `std.extent.cell` produces
the same offset with machine integers. The proof terms are ordinary Jihoo
data, so this experiment needs no new language syntax.

We keep the kernel small by building new proofs from existing rules.
When a rule changes, we revisit the proofs that depend on it. Integration
tests still check how the compiler collects and uses bounds across branches.

## Run the checks

The offline development compiler can check the proof terms on its own.

```sh
./dev
out/dev-jihoo test compiler/extent.jh
```

To verify the kernel itself, use Python 3.10 or later and Lake from the
[pinned Lean toolchain](../../proofs/lean-toolchain). With that toolchain on
`PATH` or managed by elan, run the following command from the checkout root.

```sh
python3 proofs/verify.py
```

The script prepares the development compiler, runs the Jihoo cases, reflects
the current source into Lean and asks Lake to check the proofs. It accepts
`--compiler PATH` for a prebuilt Jihoo compiler and `--lake PATH` for an
explicit Lake executable. It also recognizes the local distribution unpacked
by the [proofs workflow](../../.github/workflows/fvdd.yml) in
`out/fvdd-tools/`. There are no Lean package dependencies.

Use the script after editing Jihoo. Running Lake directly can leave the
generated inputs stale. Inspect the generated definitions and witnesses under
`out/fvdd/generated/`. Lake rebuilds changed modules and their dependents.
Ordinary builds and tests do not run Lean.

## Kernel 0

Indices are natural numbers. Variables and literal payloads have `u64`
names and values. Addition and multiplication in a proposition denote
mathematical operations. The syntax separates indices, types and proof
terms. A type is a natural equality, a natural inequality, an implication
or a dependent product over a natural number.

For example, this Jihoo program checks a proof of `∀ n, n = n` and
specializes it to 7. Run it with `out/dev-jihoo run -I compiler file.jh`.

```jihoo
import fvdd.kernel as k

fn main() {
    let x = k.Expr.Var(0)
    let body = k.Ty.EqNat(x.clone(), x.clone())
    let goal = k.Ty.Pi(0, Box.new(body))
    let p = k.Term.Abs(0, Box.new(k.Term.Refl(x.clone())))
    assert(k.check(k.Ctx.Empty, p, goal), "universal equality")
    let seven = k.Term.Inst(Box.new(p), k.Expr.Num(7))
    let instance = k.Ty.EqNat(k.Expr.Num(7), k.Expr.Num(7))
    assert(k.check(k.Ctx.Empty, seven, instance), "specialization")
}
```

The seven proof constructors implement hypothesis use, implication
introduction and elimination, natural abstraction and instantiation,
reflexivity and equality transport. Instantiation substitutes in the result
type. Generalization checks that no assumption uses the name freely.
Substitution stops under a shadowing binder and conservatively rejects a
possible capture. Use distinct names when constructing terms. Type
comparison is structural. There is no unchecked axiom constructor, universe
hierarchy, general recursion in terms or proof search.

[Typing.lean](../../proofs/Typing.lean) defines the judgment `Derives`.
`check_iff` proves that the reflected algorithm accepts exactly the
derivations of those rules, with the stated syntactic side conditions.
[Soundness.lean](../../proofs/Soundness.lean) interprets types independently.
`check_sound` proves that an accepted conclusion holds in every valuation
satisfying the context. In particular, `bound_sound` covers arbitrary
Kernel 0 certificates for inequalities between natural expressions.

```text
check Γ proof (Le demand supply) = true
  → Models ρ Γ
  → eval ρ demand ≤ eval ρ supply
```

Here `Γ` is the list of premises and `ρ` assigns each name a natural number.
The theorem `no_false` rules out a proof of `0 = 1` in the empty context.

The [arithmetic library](../../compiler/fvdd/nat.jh) supplies a fixed
context of closed order and arithmetic laws. [Arithmetic.lean](../../proofs/Arithmetic.lean)
proves the whole context true. The [term builders](../../compiler/fvdd/derive.jh)
and [extent proofs](../../compiler/fvdd/bounds.jh) can use ordinary Jihoo.
Only their proof terms establish the independently specified
[claims](../../compiler/fvdd/claims.jh).

## What the proofs cover

For the two square families, let `x` and `y` each have a strict or inclusive
upper bound `n`. Let `e` be the extra demand and `s` the slack.

| Required inequality | Necessary and sufficient conditions |
| --- | --- |
| `x*y + e ≤ n*n + s` | `e ≤ s`, or `e = s+1` with at least one strict bound |
| `x*n + y + e ≤ n*n + s` | The row bound is strict, and either `e ≤ s` or `e = s+1` with a strict column bound |

The regression still exercises the real extent checker on 96 inputs.
A successful check requires a proof for all natural coordinates. A rejection
requires a counterexample to the universal claim. For example, with an
inclusive row bound, choose `n = s+2`, `x = n` and `y = s+1`.

[Replay.lean](../../proofs/Replay.lean) reduces the 16 Jihoo-generated
terms in the Lean kernel and checks the reported verdicts. Together with
[Extents.lean](../../proofs/Extents.lean), this proves `feasible_iff` for
all `u64` offsets, including the wrapping successor comparison. The theorem
classifies the mathematical inequalities. Agreement of the production
polynomial checker with that classification is tested on the 96 inputs.

For [`std.extent.cell`](../../lib/std/extent.jh), a separate proof handles
independent row and column counts. [Cell.lean](../../proofs/Cell.lean)
checks the extracted guard and index. For a nonnegative slice length below
2⁶³, the successful branch requires the exact shape and both strict bounds.
Its `u64` offset equals the mathematical row-major index and is in range.

## Extending and trusting the result

1. State a new property and its meaning before implementing a rule. Try
   building a proof from existing laws first.
2. For an additional arithmetic premise, prove it in `theory_true`. For a
   kernel change, update the relevant typing, substitution and semantic
   proofs. A change in binding or conversion can affect several lemmas.
3. Add the public theorem to [Audit.lean](../../proofs/Audit.lean) and run
   `python3 proofs/verify.py`. The audit permits only Lean's `propext` and
   `Quot.sound` in the listed results. Warnings fail the build.

The [reflection script](../../proofs/reflect.py) reads Jihoo's `emit-ast`
output. It interprets boxes, dereferences and clones as pure values and
derived equality as structural equality. It recognizes a restricted set of
forms and rejects unsupported syntax. For `cell` it projects the guarded
read to an optional index. This projection and the Jihoo-to-Lean translation
are trusted. The separate witness replay checks concrete outputs against
the reflected definitions.

The proofs do not verify the Jihoo compiler, its generated machine code,
the runtime, resource limits, the [production polynomial checker](../../compiler/extent.jh)
on arbitrary inputs, cache invalidation or the extraction of guards from
arbitrary source programs.
Keep the integration, diagnostic, aliasing and branch-scope tests for those
boundaries. See [certified slice extents](../language/extents.md) and
[the compiler architecture](architecture.md#effect-attributes).
