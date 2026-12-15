# jihoo documentation

This directory is the source of the documentation website,
<https://jihoo-language.github.io/jihoo2/>. Each file is one page; this list is the
site's table of contents and sidebar, in order (`site/scripts/toc.mjs` reads it).
Links between pages are ordinary relative Markdown links, so the files read the
same on GitHub.

## Language

### Basics

- [A tour](language/tour.md)
- [Syntax](language/syntax.md)
- [Coming from Rust](language/from-rust.md)
- [Types](language/types.md)
- [Modules](language/modules.md)

### Memory

- [Values and ownership](language/ownership.md)
- [Borrowing](language/borrowing.md)
- [Certified slice extents](language/extents.md)
- [Closed monotone arena worlds](language/worlds.md)

### Data and code

- [Structs, enums and patterns](language/data.md)
- [Generics and traits](language/generics.md)
- [Closed type families](language/type-families.md)
- [Observer-indexed history types](language/observed-histories.md)
- [Graph divisor types](language/divisor-classes.md)
- [Compile-time evaluation](language/comptime.md)
- [Effect attributes](language/effects.md)
- [Reversible functions](language/reversible.md)
- [Exact erasure budgets](language/erasure.md)
- [Quantum circuits](language/quantum.md)
- [Clifford circuits and stabilizers](language/stabilizer.md)
- [Phase polynomials and T-count optimization](language/tcount.md)
- [Exact single-qubit synthesis and Z rotations](language/gridsynth.md)
- [ZX-calculus rewriting and circuit extraction](language/zx.md)
- [Error correction and the ASL bridge](language/qec.md)
- [Pebbling and checkpointing](language/pebbling.md)
- [Reverse-mode automatic differentiation](language/adjoint.md)
- [Reflection and derive](language/reflection.md)
- [Closures](language/closures.md)
- [Dynamic dispatch](language/dyn.md)
- [Iterator pipelines](language/iterators.md)
- [Errors](language/errors.md)
- [Data by index](language/data-oriented.md)
- [Threads](language/threads.md)

### Down to the machine

- [Unsafe code and C](language/unsafe.md)
- [Profiles and targets](language/profiles.md)
- [WebAssembly](language/webassembly.md)

## Reference

- [Standard library](reference/standard-library.md)
- [Grammar](reference/grammar.md)
- [Builtins](reference/builtins.md)
- [Command line](reference/command-line.md)

## Internals

- [Architecture](internals/architecture.md)
- [Design: jihoo 0.1](internals/redesign.md)
- [Design: closures that own what they capture](internals/move-closures.md)
- [Standalone dependent type checker](internals/dependent-kernel.md)
- [Transport and composition in the groupoid model](internals/kan.md)
- [Univalence and higher inductive types](internals/higher.md)
- [Running a path file](internals/path-files.md)
- [Self-hosting](internals/self-hosting.md)
- [Testing](internals/testing.md)
- [Roadmap](internals/roadmap.md)
- [GPU roadmap](internals/gpu-roadmap.md)
