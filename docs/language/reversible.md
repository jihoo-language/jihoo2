# Reversible functions

Put `#[reversible(inverse_name)]` on a function to generate its inverse.
Both names are ordinary functions in the same module. They have the same
parameter types, parameter modes and visibility. If the forward function is
`pub`, importers can call the inverse through the module alias.

```jihoo
#[reversible(unmix)]
pub fn mix(inout x: u8, key: u8) {
    x ^= key
    x *%= 3
    x +%= 5
}

fn main() {
    var x: u8 = 42
    mix(&x, 7)
    unmix(&x, 7)
    assert(x == 42, "round trip")
}
```

Pass the same read-only arguments to both calls. The inverse applies the
inverse updates in reverse order. For a body with only total operations,
either order of calls recovers the initial values. The checked operators
`+=` and `-=` give a partial inverse. When a checked forward call succeeds,
its inverse succeeds on that output. An inverse started on an arbitrary
value can overflow.

## Declarations

A reversible function is a safe free function with a body, a unit result,
integer parameters and at least one `inout` parameter. It can use any of
`i8` through `i128` and `u8` through `u128`. Methods, trait items, generic
functions, `extern fn`, `export fn`, `sink` parameters and contracts are
excluded. The inverse name must be unused in the module. Both functions
are available at compile time and at run time.

## Updates

The target of an update must be a bare `inout` integer parameter.

| Forward update | Inverse |
| --- | --- |
| `x += r`, `x -= r` | Checked subtraction or addition of `r` |
| `x +%= r`, `x -%= r` | Wrapping subtraction or addition of `r` |
| `x ^= r` | XOR with `r` |
| `x *%= c` with odd constant `c` | Wrapping multiply by the inverse of `c` modulo 2 to the integer width |
| `x ^= x << k` | XOR with left shifts by `k, 2k, 4k, …` below the width |
| `x ^= x >> k` on an unsigned integer | XOR with right shifts by `k, 2k, 4k, …` below the width |
| `x +%= x << k` | Wrapping multiply by the inverse of `1 + 2^k` modulo 2 to the integer width |
| `x = !x`, `x = 0 -% x` | The same update |
| `x = (x << k) \| (x >> (n - k))` on an unsigned `n`-bit integer | Rotate in the other direction |
| `mem.swap(&a, &b)` from `std.mem` | Swap the same two distinct, same-type parameters |

The ordinary operands `r` cannot read `x`. Each special shift or rotation
uses a constant `k` with `0 < k < n`. A rotation also accepts the two sides
of the OR in either order and accepts a constant expression for either
count.

## Replay and control flow

The inverse recomputes expressions using integer and bool literals, scalar
bindings, resolved constants, primitive scalar casts, bitwise operators,
wrapping arithmetic, and boolean operators and comparisons. Shift counts
must be provably in range. For example, `n & 7` is a valid count for a shift
of a byte. Checked arithmetic in a replayed expression must be known at
compile time to fit. Division, modulo and arbitrary function calls are
excluded.

- A read-only `let` binds one integer or bool, optionally with a type
  annotation. Its initializer's dependencies must stay unchanged through the
  rest of the lexical block, even across nested writes and calls. The
  inverse recomputes the lets in declaration order when it enters the block.
- An `if` condition can read bindings that neither branch writes. An
  omitted `else` is an empty branch. An `else if` is allowed.
- A `for i in lo..hi` loop (or `for _ in lo..hi`) uses same-type integer
  bounds that the body never writes. The inverse evaluates the bounds once
  and visits the same indices in descending order. Empty and descending
  ranges execute zero iterations in either direction.
- A direct call to either member of a reversible pair is inverted by calling
  its partner. Each inout argument must be a distinct `&name` naming an
  inout parameter of the caller. Read-only arguments must be independent of
  all inout arguments of that call. Reversible calls cannot form a cycle.

[Runnable hash and xorshift examples](../../examples/reversible.jh)
