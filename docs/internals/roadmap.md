# Roadmap

## Direction

jihoo2 aims for C performance and memory safety with single ownership,
scoped borrows and explicit copies. The compiler [bootstraps offline](self-hosting.md#stages)
from the [pinned seed](../../bootstrap/VERSION). Ordinary `.jh` builds
need neither Lean nor Agda.

The [standalone checker](dependent-kernel.md) in `kernel/` already checks
[univalence at every universe level](higher.md#direct-kernel-certificate)
and [parameterized higher inductive types](higher.md#higher-inductive-declarations)
(HITs). The next question is which computations must survive compilation.
In the [circle example](../../kernel/samples/circle.sexp), transport along
a path from `Bit` to itself swaps `off` and `on`. Generated code must keep
that swap even if it erases the path.

## Next

The proposed priorities are to prove type preservation and measure proof
checking costs in parallel, then compare a generated histogram with a
handwritten C loop.

### 1. Prove that path application preserves types

The [core preservation theorem](dependent-kernel.md#guarantees-and-scope)
covers `Tm`. The [higher checker](higher.md#validation-and-scope) records
[typing](../../kernel/Kernel/Higher/Rules.lean) and
[reduction](../../kernel/Kernel/Higher/Reduction.lean) separately for
`Higher.Term`. We need to connect those two judgments.

- [ ] Prove weakening and substitution for ordinary variables and
  dimensions under both kinds of binder. Start with functions, pairs and
  dependent paths. Include restriction to a face with other dimensions free.
- [ ] Prove type preservation for `Red.dbeta` in Lean. If a line has body
  `b` of type `A` along `i`, applying it at `r` must give `b[i := r]` of
  type `A[i := r]`. Cover a free coordinate as well as both endpoints.
- [ ] Replay the theorem with Lean and Nanoda. Test nested binders by
  checking that [a loop and its reverse](higher.md#try-a-proof) remain
  distinguishable after substitution even though their endpoints agree.

### 2. Track the cost of checking proofs

- [ ] Extend the [existing measurements](higher.md#measuring-proof-checking)
  with two series of inputs. Grow the length of a transport chain in one
  and the number of overlapping faces in the other.
- [ ] Record input sizes, depth budgets and separate medians for rechecking
  terms and processing source. Include a case that exhausts the budget
  and reports an inconclusive result.
- [ ] Identify the most expensive conversion and measure the effect of
  sharing repeated work. Compare timings and verdicts on the same inputs
  and host, including examples with incompatible faces.

### 3. Compile a histogram to two counters

Today the [specializer](higher.md#generating-jihoo-code) turns a closed
universe loop on three bits into reversible word operations. The
[histogram example](../../kernel/samples/histogram.sexp) proves
`Bag Bit ≃ Nat × Nat`. The two numbers count occurrences of `off` and `on`.

- [ ] Extend the example from three fixed insertions to a runtime sequence
  of bits. Specify how the two counts fit in machine words and what happens
  at the limit.
- [ ] Generate a Jihoo loop that increments the appropriate counter for
  each bit. Prove that the counter updates implement multiset insertion
  within the stated bounds. Check that no multiset or path is built in
  the loop.
- [ ] Compare the compiled result with C on empty, reordered and repeated
  inputs. Test counters near the word limit. Report native timings apart
  from proof checking and compilation.

### How to check progress

Run these from the checkout root with the [pinned Lean toolchain](dependent-kernel.md#try-a-proof).
The [Agda replay](higher.md#validation-and-scope) needs `agda` on `PATH`.
The native comparison needs a C compiler.

| Command | What it checks today |
| --- | --- |
| `./kernel/replay` | Lean tests and independent replay of exported declarations by Lean and Nanoda |
| `./kernel/replay-higher` | Cubical Agda checks the translated examples in safe mode |
| `(cd kernel && lake exe measure higher)` | Compiled checker timings for the certificate and examples |
| `./kernel/bench --check-only` | Generated word operations against C. Use `./kernel/bench` for timings |

## Further kernel work

- **Type preservation.** Extend the proof to transport, composition, Glue
  and HIT eliminators. Show that elimination commutes with restriction
  to a face.
- **General guarantees.** Establish confluence, normalization and
  consistency for the higher rules. State which conversions the checker
  can decide and prove completeness for that scope.
- **Indexed HITs.** Start with length-indexed vectors, then add a path
  swapping adjacent elements at the same length. Check dependent
  elimination and reject a boundary at the wrong index.
- **Mutual HITs.** Check strict positivity and recursive descent across
  the whole group. Reject a negative occurrence hidden in another member.
- **Use from Jihoo.** Specify which data and transport operations survive
  compilation, how they are represented and who owns them. Test an
  ordinary `.jh` caller against generated code before deciding whether the
  language needs proof syntax.

## Compiler and library work

- **Formatting.** Let [the formatter](../reference/command-line.md#source-formatting)
  rejoin lists after an edit shortens them. Preserve deliberate line
  breaks, comments and syntax, and check that a second pass changes nothing.
- **Library tests.** Add focused tests for `std.derive` and the platform
  modules where coverage still relies on whole programs.
- **Applications.** Exercise callback registration, reentrancy, threading
  and cleanup in [Banana](testing.md#banana) before extracting reusable
  wrappers. Keep the regression runnable without a display.
- **Safety and performance.** Pair accepted ownership, drop and scoped
  thread examples with rejection cases. Keep diagnostics and native
  output deterministic across worker counts on both Linux targets. Track
  [compile time and memory](testing.md#compilation-time-and-memory),
  [iterator fusion](../../benchmarks/functional-fusion/README.md) and
  [runtime against C](../../benchmarks/versus-c/README.md) separately.
- **Platforms.** Test the safe Vulkan job API on hardware as described in
  the [GPU roadmap](gpu-roadmap.md). For [UEFI](../language/profiles.md#uefi),
  add file access and arguments from loaded image options. Explore a
  simpler way to call services through a raw pointer to a table.

## Deferred features

Use small examples from real programs to decide when library support
is enough and when a language change is justified.

- **Types.** Inferred bounds for generic derives, user-defined derives,
  parameterized `dyn` traits, methods returning borrows and borrowed trait
  objects without allocation.
- **Systems.** A host-provided `std.sys`, guaranteed tail calls and a
  thread transfer rule if a library introduces thread-confined values.
- **Development tools.** Project manifests, dependency management, macros
  and bounds on `comptime` work inferred from MIR.
- **Library ideas.** Cellular sheaf cohomology with explicit obstruction
  witnesses and directed cubical models of concurrent schedules with
  replayable deadlocks.

## Completed milestones

jihoo2 branched from [jihoo](https://github.com/jihoo-language/jihoo)
after 0.5.0 and restarted versioning at 0.1.0. The 0.3 and 0.4 headings
below refer to the original jihoo releases. The
[earlier roadmap](https://github.com/jihoo-language/jihoo2/blob/fa21568d156db13b909ed59e4b66c6a71a5f964c/docs/internals/roadmap.md)
records the detailed implementation history.

### 1. Ownership and self-hosting

The [rewrite](redesign.md) introduced moves, views and borrow checking on
MIR. The [self-hosted compiler](self-hosting.md) replaced the Rust compiler
and added [compile-time evaluation](../language/comptime.md) with a heap.

### 2. Libraries and tools

[Reflection](../language/reflection.md) supports library derives and
[structs of arrays](../language/data-oriented.md). [Scoped threads](../language/threads.md)
join before borrowed data dies. The [command line](../reference/command-line.md)
provides checking, structured diagnostics, formatting, tests and an LSP server.
Libraries can express [protocol duality](../language/type-families.md),
[resource histories](../language/observed-histories.md) and
[graph divisors](../language/divisor-classes.md) as types.

### 3. Safety and performance regression baselines

[Rejection tests](testing.md#the-runner) cover moves, loans and drops.
[Differential tests](testing.md#differential-testing) compare native execution
with the compile-time interpreter and a Python reference. The
[compile benchmark](testing.md#compilation-time-and-memory) measures
checking and full builds separately.

### 4. Parallel compilation (0.3)

Faster dataflow and parallel passes reduced the time to check the compiler
from 17.0 s to 0.53 s. A full `-O2` build fell from 36.8 s to 15.2 s on
the original eight-CPU LLVM setup. Use [phase timings](../reference/command-line.md#phase-timings)
to measure a current build.

### 5. Functional composition without cost (0.4)

1. [Owned closures](move-closures.md) let functions return iterator
   pipelines with direct calls and no closure allocation.
2. [Patterns](../language/data.md) gained alternatives, borrowed `match`
   results and `let ... else`.
3. Literal format strings are checked at compile time.

### 6. Native builds and targets

Since [jihoo2 0.6.0](https://github.com/jihoo-language/jihoo2/releases/tag/v0.6.0),
tinyasm and the built-in ELF linker are the Linux defaults. Other targets
include [WebAssembly](../language/webassembly.md), [UEFI](../language/profiles.md#uefi)
and [kaguyaOS](self-hosting.md#kaguyaos). The [compiler](architecture.md)
checks [effects](../language/effects.md), [slice extents](../language/extents.md)
and [arena worlds](../language/worlds.md).

### 7. Reversible and quantum compilation

[Reversible functions](../language/reversible.md), [erasure budgets](../language/erasure.md),
[checkpointing](../language/pebbling.md) and [reverse-mode differentiation](../language/adjoint.md)
are implemented. [Quantum circuits](../language/quantum.md) run on CPUs
and Vulkan GPUs. The original RX 9060 XT run took about 9 ms of compute
for 24 qubits. The library also covers [stabilizers](../language/stabilizer.md),
[T-count optimization](../language/tcount.md), [synthesis](../language/gridsynth.md),
[ZX rewriting](../language/zx.md) and [error correction](../language/qec.md).

### 8. Standalone cubical checker

The [univalence certificate](higher.md#direct-kernel-certificate) identifies
the forward map with transport. Checked examples include [the fundamental
group of the circle](../../kernel/samples/winding.sexp), [set quotients](../../kernel/samples/quotient.sexp)
and [structure identity](higher.md#structure-identity). The [word proofs](higher.md#generating-jihoo-code)
cover bitwise expressions. Native tests exercise the printer, ABI and
generated machine code.
