# Quantum circuits

Import `std.quantum` explicitly to record circuits and run them on the threaded
CPU state-vector simulator. A `Circuit` owns the recording. Each
`alloc_zero(&c)` yields a linear `Qubit` for a wire initialized in `|0⟩`.
Pass each token to `finish`, `release_zero`, `measure` or `discard` when
you are done using it.

```jihoo
import std.quantum as q

fn main() {
    var c = q.Circuit.new()
    var a = q.alloc_zero(&c)
    var b = q.alloc_zero(&c)
    q.h(&c, &a)
    q.cnot(&c, a, &b)
    q.finish(&c, move a)
    q.finish(&c, move b)

    var sim = q.CpuSim.run(move c, 42)
    println(sim.amplitude(3).re)
    println(sim.sample())
}
```

Wire zero is the low bit of a basis index. The Bell circuit above gives
`|00⟩` and `|11⟩` equal real amplitudes. `amplitudes()` exposes the complex
state in basis-index order, `probability(i)` returns the squared magnitude
at index `i`, and `norm()` sums those probabilities. `sample()` draws a
basis index without collapsing the state. `measure_all()` draws an index
and collapses the full state to that outcome.

## Gates and wire loans

Borrow a gate's target with `&`. Controls such as `a` in `cnot(&c, a, &b)`
are shared loans. A controlled operation preserves the control's
computational-basis value and can change its relative phase through
kickback. The borrow checker rejects using the same token as a shared
control and a mutable target in one call.

The module provides `x`, `y`, `z`, `h`, `s`, `sdg`, `t`, `tdg`,
`rx`, `ry`, `rz` and `p` (phase). Rotation angles are in radians and go
before the target, as in `ry(&c, angle, &b)`. Controlled gates include
`cnot` (`cx`), `cz`, `cp` and `toffoli` (`ccx`). `swap` takes two
mutable targets and records three CNOTs.

Use `control(q, value)` to borrow a wire and specify which basis value
enables a gate. `mcx(&c, controls, &target)` applies X if all the controls
match. `controlled(&c, controls, matrix, &target)` accepts an arbitrary
unitary `Matrix` and checks the matrix's column norms and orthogonality.

## Automatically uncompute scratch wires

An ancilla can hold the result of a reversible computation while it
controls another operation. Define the computation with
`#[reversible(inverse_name)]`. In the quantum subset its parameters are
an `inout Circuit`, any shared `Qubit` controls, and one `inout Qubit`
scratch target. The compiler certifies calls to `std.quantum.x`, `cnot`
and `toffoli`, and to other certified quantum reversible routines.
Each call operates on the same circuit and scratch, with distinct
operands. The compiler emits the corresponding inverse calls in reverse
order.

```jihoo
import std.quantum as q

#[reversible(uncompute_pair)]
fn compute_pair(inout c: q.Circuit, a: q.Qubit, b: q.Qubit, inout scratch: q.Qubit) {
    q.toffoli(&c, a, b, &scratch)
}

fn cccx(inout c: q.Circuit, a: q.Qubit, b: q.Qubit, d: q.Qubit, inout target: q.Qubit) {
    q.with_ancilla2(&c, a, b, compute_pair, fn(guard) {
        let q.AncillaParts { circuit, scratch } = guard.parts()
        q.toffoli(&circuit, scratch, d, &target)
    })
}
```

`with_ancilla1` and `with_ancilla2` take a named certified function and
a compile-time closure. The closure receives a loan of the guard.
`parts()` provides the mutable circuit and shared scratch view together.
The original controls stay borrowed until the guard runs
`inverse(compute)` and records a zero check. The scratch view is read-only
and cannot escape the callback.

`release_zero` also records a zero check when retiring a token directly.
A later allocation can reuse that wire. The simulator checks that the
wire's `|1⟩` probability is below `1e-12` at the recorded gate boundary,
before any gate can use the recycled wire. `zero_leakages()` reports the
probability at every completed check. `finish` retires a token and keeps
its wire in the final state for inspection.

## Interactive execution

Start with `q.CpuSim.new(seed)` and use `inout c = &sim.circuit()` to record
gates. `sim.execute()` applies new gates and zero checks. Amplitude and
probability queries read the last executed state. `sample`, `measure_all`,
`q.measure(&sim, move bit)` and `q.discard(&sim, move bit)` execute pending
gates automatically. The single-wire measurement samples the Born
probabilities, renormalizes the selected branch and consumes the token.
Discard performs the same collapse without returning the result.
Equal seeds and operation sequences give reproducible results.

## Circuit representation

`wire_count()` gives the number of addressable wires used by the circuit.
Each entry in `gates()` gives a target wire, four complex `f64` coefficients
in row order, and two `u64` masks. The matrix acts on an amplitude pair
when `(index & control_mask) == control_value`. Each entry in
`zero_checks()` gives a wire and the number of gates to execute before
checking it. The CPU runs up to 12 wires serially and distributes larger
gate applications over disjoint amplitude pairs with `std.thread.each`.

[Runnable Deutsch–Jozsa, Bernstein–Vazirani and Toffoli parity examples](../../examples/quantum.jh)

[Reversible functions and `inverse`](reversible.md)
