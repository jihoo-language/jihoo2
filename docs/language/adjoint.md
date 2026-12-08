# Reverse-mode automatic differentiation (`#[adjoint]`)

Put `#[adjoint(vjp_name)]` or `#[adjoint(vjp_name, C)]` on a function to
synthesize a reverse-mode vector-Jacobian product (VJP) companion in MIR.
Every generated companion is registered `#[no_alloc]` and passes through the
ordinary elaboration, borrow checking, effect checking, and LLVM pipeline.

```jihoo
#[adjoint(step_vjp)]
fn step(inout x: f64, a: f64) -> f64 {
    x *= a
    x * x
}

// Generated signature:
// fn step_vjp(inout x: f64, a: f64, seed: f64, seed_x: f64,
//             inout bar_x: f64, inout bar_a: f64) -> f64
```

Calling `step_vjp(&x, a, seed, seed_x, &bar_x, &bar_a)` evaluates the forward
computation, leaves `x` at its final primal state, returns the primal result
(when the forward function returns `f32` or `f64`), and **adds** the pullback
of `(seed, seed_x)` into `(bar_x, bar_a)`.

## Declarations and companion ABI

An `#[adjoint]` function is a safe, ordinary, nongeneric free function with a
body, at least one `f32` or `f64` parameter, and a by-value result of `()`,
`f32`, or `f64`. Float parameters may be read-only (`x: f64`) or mutable
(`inout x: f64`). Integer and `bool` parameters are read-only. Type aliases to
these primitive types are resolved automatically. The companion inherits the
forward function's module and visibility, and its name must be unused in that
module. `#[adjoint]` cannot be combined with `#[reversible]` or `#[erasure]`.

The companion's parameter list is:

1. The original parameters in declaration order (with resolved primitive types).
2. A by-value return seed (`seed: R`) if the forward function returns a float.
3. One by-value final-state seed (`seed_<name>: T`) for each `inout` float
   parameter, in declaration order.
4. One `inout` cotangent accumulator (`inout bar_<name>: T`) for each float
   parameter (whether read-only or `inout`), in declaration order.

Keeping output seeds separate from input accumulators lets callers accumulate
into pre-existing cotangents and compose nested `#[adjoint]` calls cleanly,
including repeated arguments (`f(x, x)`) and overwrites (`x = g(&x)`).

## Supported operations and control flow

- **Float operations** (`f32` or `f64`): literals, float constants, `+`, `-`,
  `*`, `/`, unary `-`, `sqrt`, and `abs`.
  - For `z = x / y`, the pullback computes `q = bar_z / y`, adds `q` to `bar_x`,
    and subtracts `q * z` from `bar_y`.
  - For `z = sqrt(x)`, the pullback adds `bar_z / (2 * z)` to `bar_x`.
  - For `z = abs(x)`, the slope is `+1` for `x > 0`, `-1` for `x < 0`, `0` at
    both `+0.0` and `-0.0`, and propagates `NaN` for `NaN` input.
- **Bindings and updates**: initialized `let` and `var` float bindings, `=`,
  `+=`, `-=`, `*=`, `/=` on bare mutable float bindings, and immutable
  integer/bool `let` bindings derived from read-only inputs, constants, and
  loop indices.
- **Branches**: statement `if` / `else if` / `else` whose condition is a pure
  read-only integer/boolean expression. The condition is replayed in reverse,
  so no branch tape is needed.
- **Calls**: direct calls to other `#[adjoint]` functions in an acyclic call
  graph, with distinct `&name` actuals for `inout` parameters. Calls inside a
  loop must target transitively loop-free `#[adjoint]` functions.
- **Loops**: top-level bounded `i64` range loops (`for i in lo..hi` and
  `for i in lo..=hi`) with read-only bounds.

Generated companions are runtime-only in v1; calling a generated companion
inside `comptime` or `const` is rejected.

## Zero-checkpoint vs. Revolve loops

- **`#[adjoint(name)]` (zero checkpoints):** The compiler certifies a loop for
  zero checkpoints when every loop-carried float variable whose pre-iteration
  value is needed in the reverse pass is updated only by a bit-exact signed
  permutation (identity, swaps/copies, unary `-`), while linear-only
  accumulators (`acc += rhs` / `acc -= rhs` never read by any derivative) need
  no reconstruction. Traversal is endpoint-driven, so inclusive ranges ending
  at `i64::MAX` work without overflow.
- **`#[adjoint(name, C)]` (Revolve checkpointing):** `C` is a positive integer
  literal or integer `const` from `1` to `64`. A loop that overwrites float
  state needed by its reverse pass uses `std.pebble.RevolveStream` (requiring
  an explicit `import std.pebble`) with a stack-only checkpoint array
  `[State; C]` (capped at 64 KiB) and zero heap allocations. At most one
  checkpointed loop is allowed per function; loops that qualify for zero
  checkpoints still use zero. Empty ranges bypass the scheduler, and trip
  counts exceeding `i64::MAX` trap.

[Runnable zero-tape and Revolve oscillator example](../../examples/adjoint.jh)

[Reversible functions](reversible.md) · [Pebbling and checkpointing](pebbling.md)
