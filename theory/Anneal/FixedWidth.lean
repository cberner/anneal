-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.List.Basic
public import Anneal.BitVec
public import Anneal.LeBytes

public section

/-!
# Fixed-Width Integer Vocabulary (`Anneal.FixedWidth`)

Names for the Rust `u64` and `u128` operations that hash and checksum code is
written in, so that a specification reads like the Rust it describes. For
example, the xxh3 avalanche step

```rust
x ^= x >> 37; x = x.wrapping_mul(0x165667919E3779F9); x ^= x >> 32;
```

is `xorshift (wrappingMul (xorshift x 37) 0x165667919E3779F9) 32`.

Values are `BitVec` (`U64 = BitVec 64`, `U128 = BitVec 128`). Each operation
is defined to agree with Rust on every input, including the out-of-range
shift amounts that `wrapping_shl` and release-mode `<<` mask:

| Rust                        | Lean                       |
| --------------------------- | -------------------------- |
| `x.wrapping_add(y)`         | `wrappingAdd x y`          |
| `x.wrapping_sub(y)`         | `wrappingSub x y`          |
| `x.wrapping_mul(y)`         | `wrappingMul x y`          |
| `x ^ y`, `x & y`, `x \| y`  | `bxor`, `band`, `bor`      |
| `x >> k`, `x << k`          | `shr x k`, `shl x k`       |
| `x.rotate_left(k)`          | `rotl x k`                 |
| `x.swap_bytes()`            | `swapBytes64 x`            |
| `u64::from_le_bytes(b)`     | `u64FromLeBytes b`         |
| `x.to_le_bytes()`           | `u64ToLeBytes x`           |
| `x as u128`, `u128::from(x)`| `u64ToU128 x`              |
| `z as u64`                  | `u128Lo z`                 |
| `(z >> 64) as u64`          | `u128Hi z`                 |
| `(x as u128) * (y as u128)` | `mulWide x y`              |

The shift and rotate amounts are `Nat`, reduced modulo the width as Rust's
wrapping forms do. `u64FromLeBytes` and `u64ToLeBytes` are
`Anneal.LeBytes`'s.

`Anneal.FixedWidth.Mir` connects these operations to the values that captured
MIR computes; this module has no MIR dependency, so a specification can import
it alone.
-/

namespace Anneal.FixedWidth

/-- Rust `u8`. -/
abbrev U8 := BitVec 8
/-- Rust `u32`. -/
abbrev U32 := BitVec 32
/-- Rust `u64`. -/
abbrev U64 := BitVec 64
/-- Rust `u128`. -/
abbrev U128 := BitVec 128

/-! ## Wrapping arithmetic and bitwise operations -/

/-- `x.wrapping_add(y)`: the sum modulo `2^w`. -/
@[expose] def wrappingAdd {w : Nat} (x y : BitVec w) : BitVec w := x + y

/-- `x.wrapping_sub(y)`: the difference modulo `2^w`. -/
@[expose] def wrappingSub {w : Nat} (x y : BitVec w) : BitVec w := x - y

/-- `x.wrapping_mul(y)`: the product modulo `2^w`. -/
@[expose] def wrappingMul {w : Nat} (x y : BitVec w) : BitVec w :=
  Anneal.BitVec.mul x y

/-- `x ^ y`. -/
@[expose] def bxor {w : Nat} (x y : BitVec w) : BitVec w :=
  Anneal.BitVec.xor x y

/-- `x & y`. -/
@[expose] def band {w : Nat} (x y : BitVec w) : BitVec w :=
  Anneal.BitVec.and x y

/-- `x | y`. -/
@[expose] def bor {w : Nat} (x y : BitVec w) : BitVec w :=
  Anneal.BitVec.or x y

/-- `x >> k` on an unsigned integer, with the amount taken modulo the width as
`wrapping_shr` and release-mode `>>` do. -/
@[expose] def shr {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  Anneal.BitVec.ushr x (k % w)

/-- `x << k`, with the amount taken modulo the width as `wrapping_shl` and
release-mode `<<` do. -/
@[expose] def shl {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  Anneal.BitVec.shl x (k % w)

/-- `x ^ (x >> k)`, the xorshift step of xxHash and many mixers. -/
@[expose] def xorshift {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  bxor x (shr x k)

/-- `x.rotate_left(k)`: the bits shifted out on the left re-enter on the
right. The amount is taken modulo the width. -/
@[expose] def rotl {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  if Nat.beq (Nat.mod k w) 0 then x
  else BitVec.ofNat w (Nat.lor (Nat.shiftLeft x.toNat (Nat.mod k w))
    (Nat.shiftRight x.toNat (w - Nat.mod k w)))

/-! ## Byte order -/

/-- `x.swap_bytes()` on a `u64`: the eight bytes in reverse order. -/
@[expose] def swapBytes64 (x : U64) : U64 :=
  BitVec.ofNat 64 (Anneal.LeBytes.fromBeBytes (Anneal.LeBytes.toLeBytes 8 x))

/-! ## Widening and the 64x64 -> 128 multiply -/

/-- `x as u128` (equivalently `u128::from(x)`): zero extension. -/
@[expose] def u64ToU128 (x : U64) : U128 := Anneal.BitVec.setWidth 128 x

/-- `z as u64`: the low 64 bits. -/
@[expose] def u128Lo (z : U128) : U64 := Anneal.BitVec.setWidth 64 z

/-- `(z >> 64) as u64`: the high 64 bits. -/
@[expose] def u128Hi (z : U128) : U64 :=
  Anneal.BitVec.setWidth 64 (Anneal.BitVec.ushr z 64)

/-- `(x as u128) * (y as u128)`: the full 128-bit product, which never wraps.
-/
@[expose] def mulWide (x y : U64) : U128 :=
  wrappingMul (u64ToU128 x) (u64ToU128 y)

/-! ## Value lemmas -/

/-- `simp` normal form: `Nat.mod` as `%`, so that literal arithmetic such as
the `(BitVec.ofNat 64 37).toNat` of a shift amount evaluates. -/
@[simp] theorem nat_mod_eq_hMod (n m : Nat) : Nat.mod n m = n % m := rfl

/-- `simp` normal form: `Nat.pow` as `^`. -/
@[simp] theorem nat_pow_eq_hPow (a b : Nat) : Nat.pow a b = a ^ b := rfl

/-- `simp` normal form: a numeral `(n : BitVec w)` as `BitVec.ofNat w n`, the
form the MIR lemmas produce for captured constants, so that a constant in a
specification and the same constant in captured MIR meet syntactically. -/
@[simp] theorem ofNat_eq_bvOfNat {w : Nat} (n : Nat) :
    (OfNat.ofNat n : BitVec w) = BitVec.ofNat w n := rfl

/-- `∃ v, a = v ∧ p v` is `p a`, the shape a `checkVal` obligation takes once
its value is known. -/
@[simp] theorem exists_eq_and_self {α : Sort _} (a : α) (p : α → Prop) :
    (∃ v, a = v ∧ p v) ↔ p a :=
  ⟨fun ⟨_, h, hp⟩ => h ▸ hp, fun hp => ⟨a, rfl, hp⟩⟩

@[simp] theorem toNat_wrappingAdd {w : Nat} (x y : BitVec w) :
    (wrappingAdd x y).toNat = (x.toNat + y.toNat) % 2 ^ w := rfl

@[simp] theorem toNat_wrappingMul {w : Nat} (x y : BitVec w) :
    (wrappingMul x y).toNat = (x.toNat * y.toNat) % 2 ^ w := rfl

@[simp] theorem toNat_bxor {w : Nat} (x y : BitVec w) :
    (bxor x y).toNat = Nat.xor x.toNat y.toNat := rfl

@[simp] theorem toNat_band {w : Nat} (x y : BitVec w) :
    (band x y).toNat = Nat.land x.toNat y.toNat := rfl

@[simp] theorem toNat_bor {w : Nat} (x y : BitVec w) :
    (bor x y).toNat = Nat.lor x.toNat y.toNat := rfl

@[simp] theorem toNat_shr {w : Nat} (x : BitVec w) (k : Nat) :
    (shr x k).toNat = Nat.shiftRight x.toNat (k % w) := rfl

@[simp] theorem toNat_u64ToU128 (x : U64) : (u64ToU128 x).toNat = x.toNat := by
  unfold u64ToU128
  rw [Anneal.BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt
    (Nat.pow_le_pow_right (by decide) (by decide)))

@[simp] theorem toNat_u128Lo (z : U128) : (u128Lo z).toNat = z.toNat % 2 ^ 64 :=
  Anneal.BitVec.toNat_setWidth 64 z

@[simp] theorem toNat_u128Hi (z : U128) :
    (u128Hi z).toNat = Nat.shiftRight z.toNat 64 % 2 ^ 64 :=
  Anneal.BitVec.toNat_setWidth 64 _

/-- The 128-bit product of two `u64`s is exact. -/
@[simp] theorem toNat_mulWide (x y : U64) :
    (mulWide x y).toNat = x.toNat * y.toNat := by
  unfold mulWide
  rw [toNat_wrappingMul, toNat_u64ToU128, toNat_u64ToU128]
  apply Nat.mod_eq_of_lt
  have h : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
  rw [h]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt y.isLt))
    (Nat.mul_lt_mul_of_pos_right x.isLt (Nat.two_pow_pos 64))

/-- Widening and taking the low half is the identity. -/
@[simp] theorem u128Lo_u64ToU128 (x : U64) : u128Lo (u64ToU128 x) = x := by
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [toNat_u128Lo, toNat_u64ToU128]
  exact Nat.mod_eq_of_lt x.isLt

/-- Shifting right by 64 and taking the low half is the high half. Proved by
unfolding rather than `rfl`, so `simp` records it as a propositional step. -/
@[simp] theorem u128Lo_shr_64 (z : U128) : u128Lo (shr z 64) = u128Hi z := by
  unfold u128Lo u128Hi shr
  rfl

end Anneal.FixedWidth

end
