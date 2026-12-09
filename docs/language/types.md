# Types

| type | values |
|------|--------|
| `bool` | `true`, `false` |
| `i8` `i16` `i32` `i64` `i128` | signed integers; `int` is `i64` |
| `u8` `u16` `u32` `u64` `u128` | unsigned integers |
| `f32` `f64` | IEEE 754 floats |
| `()` | the value of a function that returns nothing |
| `(A, B)` | tuples |
| `[T; N]` | arrays of `N` values |
| `[T]` | a slice: a borrowed view of values in a row |
| `str` | a borrowed view of text (UTF-8 bytes) |
| `Name`, `Name(args)` | structs and enums, maybe generic |
| `fn(A) -> R` | a borrowed closure ([Closures](closures.md)) |
| `fnptr(A) -> R` | a function pointer |
| `*T` | a raw pointer ([Unsafe code](unsafe.md)) |
| `ref T`, `inout T` | borrows, as type arguments (`Option(ref T)`) |
| `never` | what `return`, `panic` and endless loops produce: no value |

`Vec(T)`, `String`, `Map(K, V)`, `Box(T)`, `Option(T)` and `Result(T, E)` are
library types ([Standard library](../reference/standard-library.md)).

## Integers

Integer types never mix implicitly: convert with `as`. A literal takes the
type its context expects, `i64` without one. A literal is at most
2^128 - 1, the largest `u128`; an `i128` takes one up to 2^127 - 1, and
down to -2^127 after `-`. The same holds for patterns, except that a
range pattern's ends are at most 2^127 - 1. `as` converts a literal that
already has its type, so a literal too large for `i64` needs a context:
`let x: u128 = 1 << 100` or `let y: u128 = 0xffff_ffff_ffff_ffff_ffff`.

- `+`, `-` and `*` **trap on overflow** in debug builds (the default) and
  wrap in release builds (`--release`). `+%`, `-%` and `*%` always wrap.
- `/` and `%` round towards zero. Dividing by zero stops the program;
  `MIN / -1` wraps to `MIN`.
- Shifts use the shift amount modulo the width.
- Lengths and indices are `i64`.
- `i128` and `u128` are 16 bytes, aligned to 16, as C's `__int128` on
  both targets. LLVM calls helpers for their division and their conversions
  to and from floats: libgcc's in native programs, the standard library's
  (`std/rt.jh`) in freestanding ones.

## Floats

A decimal literal rounds directly to the nearest value of its contextual
float type, with ties to even. The default type is `f64`. A conversion with
`as` uses the operand's type, so `1.25 as f32` converts the default `f64`
value to `f32`.

An integer literal in a float context must be exactly representable in
that type. `let x: f32 = 16_777_216` works, while `16_777_217` needs an
explicit conversion such as `16_777_217 as f32` to round. The integer
spelling `-0` gives positive zero in a float context. The float spelling
`-0.0` gives negative zero.

`+ - * /` and `%` (C's `fmod`) follow IEEE 754. A freestanding program
gets `fmod`, and `floor`, `ceil`, `trunc` and `round` where the machine has
no instruction for them, from the standard library (`std/rt.jh`), a native
one from libm. Converting an integer to a float with `as` rounds directly
to the destination precision with ties to even. Converting a float to an
integer truncates toward zero and saturates to the destination range. NaN
becomes 0. The same conversion rules apply during compile-time evaluation.

`x.to_bits()` is a float's IEEE 754 bits (`u64` for `f64`, `u32` for
`f32`), and `f64.from_bits(b)` and `f32.from_bits(b)` the float of given
bits, in compiled code and at compile time alike.

`println(x)` and `to_string()` write a float as the shortest decimal that
reads back as the same value (`0.1`, `1.0`, `-0.0`, `NaN`, `inf`), with an
exponent below 1e-4 and from 1e16 on (`1e-5`, `1e16`). The digits are
computed exactly, without float arithmetic. [`std.fmt`](../reference/standard-library.md#formatting)
gives a fixed number of digits (`{:.2}`) or an exponent (`{:e}`), rounded
half to even.

## Conversions

`as` converts between integers (truncating or extending), integers and
floats, `bool` to integers, enums without payloads to integers, pointers to
pointers, and pointers to and from `i64`/`u64`.

## Arrays

In `[T; N]` and `[value; N]`, `N` is a compile-time integer in the range
`0..=9223372036854775807`, the nonnegative values representable as `i64`.

An array `a` of type `[T; N]` has a read-only field `a.len` of type `i64`
whose value is `N`. Reading it evaluates `a` and follows the borrowing
rules of `a[..].len`.

## Views

`str`, slices, closures and borrows are *views*: they point into values
owned elsewhere. A struct or enum that contains a view, or is instantiated
with one (`Vec(str)`, `Option(ref T)`), is a view too. The compiler follows
what each view borrows and makes sure it is not used after that goes away
([Borrowing](borrowing.md#views)).
