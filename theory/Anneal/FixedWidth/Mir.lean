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
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.FixedWidth
public import Anneal.Core.BitVecMirBridge
public import Anneal.MirWp.Scalars
public import Anneal.MirWp.V2Memory.Refs
public import Anneal.MirSymExec.V2.Values
public import Anneal.MirSymExec.V2.Soundness.CoreCalls

public section

/-!
# Fixed-Width Vocabulary on MIR Values (`Anneal.FixedWidth.Mir`)

Embeds `Anneal.FixedWidth`'s `U64` and `U128` into MIR values (`u64 x`,
`u128 z`) and states, as `@[simp]` lemmas, what each MIR operation computes on
them in that vocabulary:

* `valBinOp?` (the evaluator behind `SymValV2.binOp`) for `.add`, `.sub`,
  `.mul`, `.bitXor`, `.bitAnd`, `.bitOr`, `.shr` and `.shl`;
* `valIntCast?` (behind `SymValV2.intCast`) for `as u64` and `as u128`;
* `execCoreCallOpWithMemOutcome` (behind `SymValV2.coreCall`) for
  `u128::from`, `rotate_left`, and `swap_bytes`;
* `checkValV2`, for the `checkVal` obligations symbolic execution emits.

A constant operand `.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩` with
`n < 2 ^ 64` rewrites to `u64 n` (`scalar_i64_ofNat`), so captured constants
join the vocabulary too. Shift amounts are the literal operands rustc emits
(`x >> 37` shifts by an `i32` constant), of any width and signedness.

The `evalFrom_*` lemmas at the end restate how `SymValV2.evalFrom` steps
through `.arg`, `.conc`, `.binOp` and `.intCast`, in a form that keeps the
kernel's check of a `simp` proof cheap (see that section). With all of these
`simp` evaluates a straight-line `SymValV2` over `u64` arguments to
`some (u64 e)`, with `e` written in the vocabulary.
`Anneal.FixedWidth.Exec` turns that into a verification theorem.
-/

namespace Anneal.FixedWidth

open Trusted.MirAst Trusted.MirSemantics Anneal.Core Anneal.InitLemmas
open Anneal.MirWp Anneal.MirSymExec.V2

/-! ## Embedding -/

/-- A `u64` MIR value. -/
@[expose] noncomputable def u64 (x : U64) : Val :=
  .scalar (bvToScalar .i64 false x)

/-- A `u128` MIR value. -/
@[expose] noncomputable def u128 (z : U128) : Val :=
  .scalar (bvToScalar .i128 false z)

/-- A `u32` MIR value, the type of `rotate_left`'s amount. -/
@[expose] noncomputable def u32 (k : U32) : Val :=
  .scalar (bvToScalar .i32 false k)

/-- A `u8` MIR value. -/
@[expose] noncomputable def u8 (b : U8) : Val :=
  .scalar (bvToScalar .i8 false b)

/-- A `[u8; N]` MIR value holding the bytes `bs`, as `to_le_bytes` returns
and `from_le_bytes` takes. -/
@[expose] noncomputable def bytesVal (bs : List U8) : Val :=
  .array (bs.map u8)

/-- The MIR type `u64`. -/
abbrev u64Ty : MirTy := .int .i64 false
/-- The MIR type `u128`. -/
abbrev u128Ty : MirTy := .int .i128 false

theorem u64_injective {x y : U64} (h : u64 x = u64 y) : x = y := by
  injection h with h
  exact bvToScalar_injective h

theorem u128_injective {x y : U128} (h : u128 x = u128 y) : x = y := by
  injection h with h
  exact bvToScalar_injective h

/-- Every value of type `u64` is `u64 x` for some `x`. -/
theorem exists_u64_of_checkValV2 {v : Val} (h : checkValV2 v u64Ty = true) :
    ∃ x, v = u64 x := by
  let ⟨b, hv, ht⟩ := checkValV2_int_iff.mp h
  refine ⟨BitVec.ofNat 64 b.toNat, ?_⟩
  rw [hv]
  have hb : b.toNat < Nat.pow 2 64 := by
    have h' := nat_mod_lt b.toNat (intWidth_modulus_pos .i64)
    rw [← toNat_truncateBits, ht] at h'
    exact h'
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i64 false)
  apply Anneal.BitVec.eq_of_toNat_eq
  change b.toNat = Nat.mod (Nat.mod b.toNat (Nat.pow 2 64)) (Nat.pow 2 128)
  rw [nat_mod_eq_of_lt hb, nat_mod_eq_of_lt b.isLt]

/-! ## Constants -/

/-- A captured `u64` constant is `u64` of its value. -/
@[simp] theorem scalar_i64_ofNat (n : Nat) (h : n < 2 ^ 64) :
    Val.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩ = u64 (BitVec.ofNat 64 n) := by
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i64 false)
  apply Anneal.BitVec.eq_of_toNat_eq
  change Nat.mod n (Nat.pow 2 128) =
    Nat.mod (Nat.mod n (Nat.pow 2 64)) (Nat.pow 2 128)
  rw [nat_mod_eq_of_lt h]

/-- A captured `u128` constant is `u128` of its value. -/
@[simp] theorem scalar_i128_ofNat (n : Nat) :
    Val.scalar ⟨.i128, false, BitVec.ofNat 128 n⟩ =
      u128 (BitVec.ofNat 128 n) := by
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i128 false)
  apply Anneal.BitVec.eq_of_toNat_eq
  change Nat.mod n (Nat.pow 2 128) =
    Nat.mod (Nat.mod n (Nat.pow 2 128)) (Nat.pow 2 128)
  rw [nat_mod_eq_of_lt (nat_mod_lt n (Nat.two_pow_pos 128))]


/-- A captured `u32` constant is `u32` of its value. -/
@[simp] theorem scalar_i32_ofNat (n : Nat) (h : n < 2 ^ 32) :
    Val.scalar ⟨.i32, false, BitVec.ofNat 128 n⟩ = u32 (BitVec.ofNat 32 n) := by
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i32 false)
  apply Anneal.BitVec.eq_of_toNat_eq
  change Nat.mod n (Nat.pow 2 128) =
    Nat.mod (Nat.mod n (Nat.pow 2 32)) (Nat.pow 2 128)
  rw [nat_mod_eq_of_lt h]

/-- A constant that symbolic execution truncated to 64 bits is `u64` of its
value. -/
@[simp] theorem scalar_i64_truncate_ofNat (n : Nat) :
    Val.scalar ⟨.i64, false, truncateBits .i64 (BitVec.ofNat 128 n)⟩ =
      u64 (BitVec.ofNat 64 n) := by
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i64 false)
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [toNat_truncateBits]
  change Nat.mod (Nat.mod n (Nat.pow 2 128)) (Nat.pow 2 64) =
    Nat.mod (Nat.mod n (Nat.pow 2 64)) (Nat.pow 2 128)
  rw [nat_mod_mod_of_dvd
      (by decide : Nat.mod (Nat.pow 2 128) (Nat.pow 2 64) = 0),
    nat_mod_eq_of_lt (Nat.lt_trans (nat_mod_lt n (Nat.two_pow_pos 64))
      (by decide : Nat.pow 2 64 < Nat.pow 2 128))]

/-- Truncating a small constant to any width keeps it. Symbolic execution
truncates every constant operand to its type's width, so this exposes the
literal amount of a shift such as `>> 64` (an `i32` constant), whatever its
width and signedness, to the shift lemmas below. -/
@[simp] theorem truncateBits_ofNat_small (w : IntWidth) (n : Nat)
    (h : n < 256) :
    truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [toNat_truncateBits]
  have h128 : n < Nat.pow 2 128 := Nat.lt_trans h (by decide)
  have hw : 256 ≤ intWidthModulus w := by cases w <;> decide
  change Nat.mod (Nat.mod n (Nat.pow 2 128)) (intWidthModulus w) =
    Nat.mod n (Nat.pow 2 128)
  rw [nat_mod_eq_of_lt h128, nat_mod_eq_of_lt (Nat.lt_of_lt_of_le h hw)]

/-- A constant that symbolic execution truncated to 32 bits is `u32` of its
value. -/
@[simp] theorem scalar_i32_truncate_ofNat (n : Nat) :
    Val.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 n)⟩ =
      u32 (BitVec.ofNat 32 n) := by
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i32 false)
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [toNat_truncateBits]
  change Nat.mod (Nat.mod n (Nat.pow 2 128)) (Nat.pow 2 32) =
    Nat.mod (Nat.mod n (Nat.pow 2 32)) (Nat.pow 2 128)
  rw [nat_mod_mod_of_dvd
      (by decide : Nat.mod (Nat.pow 2 128) (Nat.pow 2 32) = 0),
    nat_mod_eq_of_lt (Nat.lt_trans (nat_mod_lt n (Nat.two_pow_pos 32))
      (by decide : Nat.pow 2 32 < Nat.pow 2 128))]

/-- A constant that symbolic execution truncated to 128 bits is `u128` of its
value. -/
@[simp] theorem scalar_i128_truncate_ofNat (n : Nat) :
    Val.scalar ⟨.i128, false, truncateBits .i128 (BitVec.ofNat 128 n)⟩ =
      u128 (BitVec.ofNat 128 n) := by
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i128 false)
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [toNat_truncateBits]
  change Nat.mod (Nat.mod n (Nat.pow 2 128)) (Nat.pow 2 128) =
    Nat.mod (Nat.mod n (Nat.pow 2 128)) (Nat.pow 2 128)
  rfl

/-! ## Type checks -/

@[simp] theorem checkValV2_u64 (x : U64) : checkValV2 (u64 x) u64Ty = true :=
  checkVal_bvToScalar .i64 false x

@[simp] theorem checkValV2_u128 (z : U128) :
    checkValV2 (u128 z) u128Ty = true :=
  checkVal_bvToScalar .i128 false z

@[simp] theorem checkValV2_u32 (k : U32) :
    checkValV2 (u32 k) (.int .i32 false) = true :=
  checkVal_bvToScalar .i32 false k

/-! ## Same-width binary operations -/

section BinOps

private theorem valBinOp?_of_eval {op : BinOp} {l r v : Val}
    (h : evalBinOp op l r = .ok v) : valBinOp? op l r = some v := by
  unfold valBinOp?
  rw [h]

/-! Capture emits `x.wrapping_add(y)`, `wrapping_sub` and `wrapping_mul` as
`sysrootCall`s, which evaluate the matching `BinOp`. -/

@[simp] theorem sysrootNumBinOp_wrappingAdd :
    sysrootNumBinOp .wrappingAdd = .add := rfl

@[simp] theorem sysrootNumBinOp_wrappingSub :
    sysrootNumBinOp .wrappingSub = .sub := rfl

@[simp] theorem sysrootNumBinOp_wrappingMul :
    sysrootNumBinOp .wrappingMul = .mul := rfl

@[simp] theorem valBinOp?_add_u64 (x y : U64) :
    valBinOp? .add (u64 x) (u64 y) = some (u64 (wrappingAdd x y)) :=
  valBinOp?_of_eval (evalBinOp_add_eq_add .i64 false x y)

@[simp] theorem valBinOp?_sub_u64 (x y : U64) :
    valBinOp? .sub (u64 x) (u64 y) = some (u64 (wrappingSub x y)) :=
  valBinOp?_of_eval (evalBinOp_sub_eq_sub .i64 false x y)

@[simp] theorem valBinOp?_mul_u64 (x y : U64) :
    valBinOp? .mul (u64 x) (u64 y) = some (u64 (wrappingMul x y)) :=
  valBinOp?_of_eval (evalBinOp_mul_eq_mul .i64 false x y)

@[simp] theorem valBinOp?_bitXor_u64 (x y : U64) :
    valBinOp? .bitXor (u64 x) (u64 y) = some (u64 (bxor x y)) :=
  valBinOp?_of_eval (evalBinOp_bitXor_eq_xor .i64 false x y)

@[simp] theorem valBinOp?_bitAnd_u64 (x y : U64) :
    valBinOp? .bitAnd (u64 x) (u64 y) = some (u64 (band x y)) :=
  valBinOp?_of_eval (evalBinOp_bitAnd_eq_and .i64 false x y)

@[simp] theorem valBinOp?_bitOr_u64 (x y : U64) :
    valBinOp? .bitOr (u64 x) (u64 y) = some (u64 (bor x y)) :=
  valBinOp?_of_eval (evalBinOp_bitOr_eq_or .i64 false x y)

@[simp] theorem valBinOp?_add_u128 (x y : U128) :
    valBinOp? .add (u128 x) (u128 y) = some (u128 (wrappingAdd x y)) :=
  valBinOp?_of_eval (evalBinOp_add_eq_add .i128 false x y)

@[simp] theorem valBinOp?_sub_u128 (x y : U128) :
    valBinOp? .sub (u128 x) (u128 y) = some (u128 (wrappingSub x y)) :=
  valBinOp?_of_eval (evalBinOp_sub_eq_sub .i128 false x y)

@[simp] theorem valBinOp?_mul_u128 (x y : U128) :
    valBinOp? .mul (u128 x) (u128 y) = some (u128 (wrappingMul x y)) :=
  valBinOp?_of_eval (evalBinOp_mul_eq_mul .i128 false x y)

@[simp] theorem valBinOp?_bitXor_u128 (x y : U128) :
    valBinOp? .bitXor (u128 x) (u128 y) = some (u128 (bxor x y)) :=
  valBinOp?_of_eval (evalBinOp_bitXor_eq_xor .i128 false x y)

@[simp] theorem valBinOp?_bitAnd_u128 (x y : U128) :
    valBinOp? .bitAnd (u128 x) (u128 y) = some (u128 (band x y)) :=
  valBinOp?_of_eval (evalBinOp_bitAnd_eq_and .i128 false x y)

@[simp] theorem valBinOp?_bitOr_u128 (x y : U128) :
    valBinOp? .bitOr (u128 x) (u128 y) = some (u128 (bor x y)) :=
  valBinOp?_of_eval (evalBinOp_bitOr_eq_or .i128 false x y)

/-! ## Shifts by a literal amount -/

/-- A literal shift amount below 128 decodes to itself at every width and
signedness. -/
private theorem decode_shiftAmt (wR : IntWidth) (sR : Bool) {k : Nat}
    (hk : k < 128) :
    decodeScalar ⟨wR, sR, BitVec.ofNat 128 k⟩ =
      Int.ofNat (BitVec.ofNat 128 k).toNat := by
  have hk' : (BitVec.ofNat 128 k).toNat < 128 := by
    change Nat.mod k (Nat.pow 2 128) < 128
    rw [nat_mod_eq_of_lt (Nat.lt_trans hk (by decide))]
    exact hk
  cases sR with
  | false =>
    apply decodeScalar_unsigned_of_lt
    cases wR <;> exact Nat.lt_of_lt_of_le hk' (by decide)
  | true =>
    apply decodeScalar_signed_of_lt_half
    cases wR <;> exact Nat.lt_of_lt_of_le hk' (by decide)

private theorem toNat_ofNat_128_of_lt {k : Nat} (hk : k < 128) :
    (BitVec.ofNat 128 k).toNat = k :=
  nat_mod_eq_of_lt (Nat.lt_trans hk (by decide))

@[simp] theorem valBinOp?_shr_u64 (x : U64) (wR : IntWidth) (sR : Bool)
    (k : Nat) (hk : k < 128) :
    valBinOp? .shr (u64 x) (.scalar ⟨wR, sR, BitVec.ofNat 128 k⟩) =
      some (u64 (shr x k)) := by
  have hx : (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i64 := by
    change Nat.mod x.toNat (Nat.pow 2 128) < Nat.pow 2 64
    rw [nat_mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
    exact x.isLt
  apply valBinOp?_of_eval
  refine (evalBinOp_shr_unsigned_of_decode_eq .i64 wR sR hx
    (decode_shiftAmt wR sR hk)).trans ?_
  rw [toNat_ofNat_128_of_lt hk]
  apply congrArg Except.ok
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i64 false)
  apply Anneal.BitVec.eq_of_toNat_eq
  change Nat.mod
      (Nat.shiftRight (Nat.mod x.toNat (Nat.pow 2 128)) (Nat.mod k 64))
      (Nat.pow 2 128) =
    Nat.mod (Nat.shiftRight x.toNat (Nat.mod k 64)) (Nat.pow 2 128)
  rw [nat_mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

@[simp] theorem valBinOp?_shr_u128 (x : U128) (wR : IntWidth) (sR : Bool)
    (k : Nat) (hk : k < 128) :
    valBinOp? .shr (u128 x) (.scalar ⟨wR, sR, BitVec.ofNat 128 k⟩) =
      some (u128 (shr x k)) := by
  have hx : (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i128 := by
    change Nat.mod x.toNat (Nat.pow 2 128) < Nat.pow 2 128
    rw [nat_mod_eq_of_lt x.isLt]
    exact x.isLt
  apply valBinOp?_of_eval
  refine (evalBinOp_shr_unsigned_of_decode_eq .i128 wR sR hx
    (decode_shiftAmt wR sR hk)).trans ?_
  rw [toNat_ofNat_128_of_lt hk]
  apply congrArg Except.ok
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i128 false)
  apply Anneal.BitVec.eq_of_toNat_eq
  change Nat.mod
      (Nat.shiftRight (Nat.mod x.toNat (Nat.pow 2 128)) (Nat.mod k 128))
      (Nat.pow 2 128) =
    Nat.mod (Nat.shiftRight x.toNat (Nat.mod k 128)) (Nat.pow 2 128)
  rw [nat_mod_eq_of_lt x.isLt]

@[simp] theorem valBinOp?_shl_u64 (x : U64) (wR : IntWidth) (sR : Bool)
    (k : Nat) (hk : k < 128) :
    valBinOp? .shl (u64 x) (.scalar ⟨wR, sR, BitVec.ofNat 128 k⟩) =
      some (u64 (shl x k)) := by
  have hx : (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i64 := by
    change Nat.mod x.toNat (Nat.pow 2 128) < Nat.pow 2 64
    rw [nat_mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
    exact x.isLt
  apply valBinOp?_of_eval
  refine (evalBinOp_shl_unsigned_of_decode_eq .i64 wR sR hx
    (decode_shiftAmt wR sR hk)).trans ?_
  rw [toNat_ofNat_128_of_lt hk]
  apply congrArg Except.ok
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i64 false)
  apply Anneal.BitVec.eq_of_toNat_eq
  change Nat.mod (Nat.mod (Nat.shiftLeft (Nat.mod x.toNat (Nat.pow 2 128))
      (Nat.mod k 64)) (Nat.pow 2 64)) (Nat.pow 2 128) =
    Nat.mod (Nat.mod (Nat.shiftLeft x.toNat (Nat.mod k 64)) (Nat.pow 2 64))
      (Nat.pow 2 128)
  rw [nat_mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

@[simp] theorem valBinOp?_shl_u128 (x : U128) (wR : IntWidth) (sR : Bool)
    (k : Nat) (hk : k < 128) :
    valBinOp? .shl (u128 x) (.scalar ⟨wR, sR, BitVec.ofNat 128 k⟩) =
      some (u128 (shl x k)) := by
  have hx : (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i128 := by
    change Nat.mod x.toNat (Nat.pow 2 128) < Nat.pow 2 128
    rw [nat_mod_eq_of_lt x.isLt]
    exact x.isLt
  apply valBinOp?_of_eval
  refine (evalBinOp_shl_unsigned_of_decode_eq .i128 wR sR hx
    (decode_shiftAmt wR sR hk)).trans ?_
  rw [toNat_ofNat_128_of_lt hk]
  apply congrArg Except.ok
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk .i128 false)
  apply Anneal.BitVec.eq_of_toNat_eq
  change Nat.mod (Nat.mod (Nat.shiftLeft (Nat.mod x.toNat (Nat.pow 2 128))
      (Nat.mod k 128)) (Nat.pow 2 128)) (Nat.pow 2 128) =
    Nat.mod (Nat.mod (Nat.shiftLeft x.toNat (Nat.mod k 128)) (Nat.pow 2 128))
      (Nat.pow 2 128)
  rw [nat_mod_eq_of_lt x.isLt]

/-! ## Shifts by a `u64` or `u32` amount

A captured constant amount of type `u64` or `u32` is rewritten to `u64 k` or
`u32 k` by `scalar_i64_ofNat` and `scalar_i32_ofNat` before the shift is
evaluated, so these forms cover it, as well as amounts computed at run time.
-/

@[simp] theorem valBinOp?_shr_u64_u64 (x k : U64) :
    valBinOp? .shr (u64 x) (u64 k) = some (u64 (shr x k.toNat)) :=
  valBinOp?_of_eval (evalBinOp_shr_unsigned_eq_ushr .i64 .i64 x k)

@[simp] theorem valBinOp?_shr_u64_u32 (x : U64) (k : U32) :
    valBinOp? .shr (u64 x) (u32 k) = some (u64 (shr x k.toNat)) :=
  valBinOp?_of_eval (evalBinOp_shr_unsigned_eq_ushr .i64 .i32 x k)

@[simp] theorem valBinOp?_shl_u64_u64 (x k : U64) :
    valBinOp? .shl (u64 x) (u64 k) = some (u64 (shl x k.toNat)) :=
  valBinOp?_of_eval (evalBinOp_shl_unsigned_eq_shl .i64 .i64 x k)

@[simp] theorem valBinOp?_shl_u64_u32 (x : U64) (k : U32) :
    valBinOp? .shl (u64 x) (u32 k) = some (u64 (shl x k.toNat)) :=
  valBinOp?_of_eval (evalBinOp_shl_unsigned_eq_shl .i64 .i32 x k)

@[simp] theorem valBinOp?_shr_u128_u64 (x : U128) (k : U64) :
    valBinOp? .shr (u128 x) (u64 k) = some (u128 (shr x k.toNat)) :=
  valBinOp?_of_eval (evalBinOp_shr_unsigned_eq_ushr .i128 .i64 x k)

@[simp] theorem valBinOp?_shr_u128_u32 (x : U128) (k : U32) :
    valBinOp? .shr (u128 x) (u32 k) = some (u128 (shr x k.toNat)) :=
  valBinOp?_of_eval (evalBinOp_shr_unsigned_eq_ushr .i128 .i32 x k)

@[simp] theorem valBinOp?_shl_u128_u64 (x : U128) (k : U64) :
    valBinOp? .shl (u128 x) (u64 k) = some (u128 (shl x k.toNat)) :=
  valBinOp?_of_eval (evalBinOp_shl_unsigned_eq_shl .i128 .i64 x k)

@[simp] theorem valBinOp?_shl_u128_u32 (x : U128) (k : U32) :
    valBinOp? .shl (u128 x) (u32 k) = some (u128 (shl x k.toNat)) :=
  valBinOp?_of_eval (evalBinOp_shl_unsigned_eq_shl .i128 .i32 x k)

end BinOps

/-! ## Casts -/

private theorem valIntCast?_of_eval {ty : MirTy} {v r : Val}
    (h : evalIntToIntCast v ty = .ok r) : valIntCast? ty v = some r := by
  unfold valIntCast?
  rw [h]

/-- `z as u64` keeps the low 64 bits. -/
@[simp] theorem valIntCast?_u128_u64 (z : U128) :
    valIntCast? u64Ty (u128 z) = some (u64 (u128Lo z)) :=
  valIntCast?_of_eval (evalIntToIntCast_unsigned_eq_setWidth .i128 .i64 false z)

/-- `x as u128` zero-extends. -/
@[simp] theorem valIntCast?_u64_u128 (x : U64) :
    valIntCast? u128Ty (u64 x) = some (u128 (u64ToU128 x)) :=
  valIntCast?_of_eval (evalIntToIntCast_unsigned_eq_setWidth .i64 .i128 false x)

/-- `x as u64` on a `u64` is the identity. -/
@[simp] theorem valIntCast?_u64_u64 (x : U64) :
    valIntCast? u64Ty (u64 x) = some (u64 x) := by
  refine (valIntCast?_of_eval
    (evalIntToIntCast_unsigned_eq_setWidth .i64 .i64 false x)).trans ?_
  apply congrArg (fun y => some (u64 y))
  apply Anneal.BitVec.eq_of_toNat_eq
  exact (Anneal.BitVec.toNat_setWidth (w := 64) 64 x).trans
    (nat_mod_eq_of_lt x.isLt)

/-! ## Core calls -/

/-- `u128::from(x)` zero-extends. -/
@[simp] theorem execCoreCall_intFrom_u64_u128 (ms : MemoryState) (x : U64) :
    execCoreCallOpWithMemOutcome ms (.intFrom .i64 false .i128 false)
        [(u64Ty, u64 x)] u128Ty = .ok (u128 (u64ToU128 x)) ms :=
  coreCallOutcome_ok_of_primitive ms
    (evalIntToIntCast_unsigned_eq_setWidth .i64 .i128 false x)

private theorem toNat_truncate_u64 (x : U64) :
    (truncateBits .i64 (bvZeroExtend 128 x)).toNat = x.toNat :=
  (congrArg BitVec.toNat (truncateBits_bvZeroExtend .i64 x)).trans
    (toNat_bvZeroExtend_of_le (by decide) x)

private theorem toNat_truncate_u32 (k : U32) :
    (truncateBits .i32 (bvZeroExtend 128 k)).toNat = k.toNat :=
  (congrArg BitVec.toNat (truncateBits_bvZeroExtend .i32 k)).trans
    (toNat_bvZeroExtend_of_le (by decide) k)

/-- `x.rotate_left(k)` on a `u64`. -/
@[simp] theorem execCoreCall_rotateLeft_u64 (ms : MemoryState) (x : U64)
    (k : U32) :
    execCoreCallOpWithMemOutcome ms (.numRotateLeft .i64 false)
        [(u64Ty, u64 x), (.int .i32 false, u32 k)] u64Ty =
      .ok (u64 (rotl x k.toNat)) ms := by
  show CoreCallOutcome.ok (Val.scalar ⟨.i64, false, truncateBits .i64
      (BitVec.ofNat 128
        (if Nat.beq
            (Nat.mod (truncateBits .i32 (bvZeroExtend 128 k)).toNat 64) 0
         then (truncateBits .i64 (bvZeroExtend 128 x)).toNat
         else Nat.lor
           (Nat.shiftLeft (truncateBits .i64 (bvZeroExtend 128 x)).toNat
             (Nat.mod (truncateBits .i32 (bvZeroExtend 128 k)).toNat 64))
           (Nat.shiftRight (truncateBits .i64 (bvZeroExtend 128 x)).toNat
             (64 -
               Nat.mod (truncateBits .i32 (bvZeroExtend 128 k)).toNat 64))))⟩)
      ms = _
  rw [toNat_truncate_u64, toNat_truncate_u32, scalar_i64_truncate_ofNat]
  apply congrArg (fun v => CoreCallOutcome.ok v ms)
  apply congrArg u64
  unfold rotl
  cases Nat.beq (Nat.mod k.toNat 64) 0 with
  | true =>
    apply Anneal.BitVec.eq_of_toNat_eq
    change Nat.mod x.toNat (Nat.pow 2 64) = x.toNat
    exact nat_mod_eq_of_lt x.isLt
  | false => rfl

/-- `x.swap_bytes()` on a `u64`. -/
@[simp] theorem execCoreCall_swapBytes_u64 (ms : MemoryState) (x : U64) :
    execCoreCallOpWithMemOutcome ms (.numSwapBytes .i64 false)
        [(u64Ty, u64 x)] u64Ty = .ok (u64 (swapBytes64 x)) ms := by
  show CoreCallOutcome.ok (Val.scalar ⟨.i64, false, truncateBits .i64
      (BitVec.ofNat 128 (swapBytesBits .i64
        (truncateBits .i64 (bvZeroExtend 128 x)).toNat))⟩) ms = _
  rw [toNat_truncate_u64, scalar_i64_truncate_ofNat]
  apply congrArg (fun v => CoreCallOutcome.ok (u64 v) ms)
  unfold swapBytes64
  apply congrArg (BitVec.ofNat 64)
  unfold swapBytesBits
  exact (congrArg (decodeUInt .big) (encodeUInt_little_eq_toLeBytes 8 x)).trans
    (decodeUInt_big_eq_fromBeBytes _)

private theorem ite_bool_eq_false {α : Type} {b : Bool} {t e : α}
    (h : b = false) : (if b = true then t else e) = e := by
  subst h
  rfl

private theorem length_map_u8 : ∀ bs : List U8, (bs.map u8).length = bs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (length_map_u8 rest)

private theorem byteArrayVals?_map_u8 : ∀ bs : List U8,
    byteArrayVals? (bs.map u8) = some (bs.map UInt8.ofBitVec)
  | [] => rfl
  | b :: rest => by
    have hb : UInt8.ofNat (bvZeroExtend 128 b).toNat = UInt8.ofBitVec b := by
      show UInt8.ofBitVec (BitVec.ofNat 8 (bvZeroExtend 128 b).toNat) =
        UInt8.ofBitVec b
      rw [toNat_bvZeroExtend_of_le (by decide) b]
      exact congrArg UInt8.ofBitVec (ofNat_toNat_self b)
    show (if IntWidth.beq .i8 .i8 && !false && (bvToScalar .i8 false b).wf then
      (match byteArrayVals? (rest.map u8) with
        | some bs => some (UInt8.ofNat (bvZeroExtend 128 b).toNat :: bs)
        | none => none) else none) = _
    rw [bvToScalar_wf .i8 false b, byteArrayVals?_map_u8 rest, hb]
    rfl

private theorem map_byteScalar_ofBitVec : ∀ bs : List U8,
    (bs.map UInt8.ofBitVec).map
        (fun b => Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) =
      bs.map u8
  | [] => rfl
  | _ :: rest => congrArg (List.cons _) (map_byteScalar_ofBitVec rest)

private theorem execIntFromBytes_u64 (bs : List U8) (h : bs.length = 8) :
    execIntFromBytes .little .i64 false
        [(.array (.int .i8 false) 8, bytesVal bs)] u64Ty =
      .ok (u64 (Anneal.LeBytes.u64FromLeBytes bs)) := by
  unfold execIntFromBytes bytesVal
  dsimp only
  rw [length_map_u8, h, byteArrayVals?_map_u8, ite_bool_eq_false (by decide)]
  dsimp only
  rw [decodeUInt_little_eq_fromLeBytes]
  exact congrArg Except.ok (scalar_i64_truncate_ofNat _)

/-- `u64::from_le_bytes(b)`. -/
@[simp] theorem execCoreCall_fromLeBytes_u64 (ms : MemoryState) (bs : List U8)
    (h : bs.length = 8) :
    execCoreCallOpWithMemOutcome ms (.intFromLeBytes .i64 false)
        [(.array (.int .i8 false) 8, bytesVal bs)] u64Ty =
      .ok (u64 (Anneal.LeBytes.u64FromLeBytes bs)) ms :=
  coreCallOutcome_ok_of_primitive ms (execIntFromBytes_u64 bs h)

private theorem execIntToBytes_u64 (x : U64) :
    execIntToBytes .little .i64 false [(u64Ty, u64 x)]
        (.array (.int .i8 false) 8) =
      .ok (bytesVal (Anneal.LeBytes.u64ToLeBytes x)) := by
  unfold execIntToBytes u64
  dsimp only
  rw [bvToScalar_wf .i64 false x]
  dsimp only [bvToScalar]
  refine (ite_bool_eq_false ?_).trans ?_
  decide
  rw [toNat_bvZeroExtend_of_le (w := 8 * IntWidth.i64.byteSize) (by decide) x]
  exact congrArg (fun l => Except.ok (Val.array l))
    ((congrArg (List.map _) (encodeUInt_little_eq_toLeBytes 8 x)).trans
      (map_byteScalar_ofBitVec _))

/-- `x.to_le_bytes()` on a `u64`. -/
@[simp] theorem execCoreCall_toLeBytes_u64 (ms : MemoryState) (x : U64) :
    execCoreCallOpWithMemOutcome ms (.intToLeBytes .i64 false)
        [(u64Ty, u64 x)] (.array (.int .i8 false) 8) =
      .ok (bytesVal (Anneal.LeBytes.u64ToLeBytes x)) ms :=
  coreCallOutcome_ok_of_primitive ms (execIntToBytes_u64 x)

/-! ## Evaluating symbolic values

`SymValV2.evalFrom_binOp` and its siblings hold by `rfl`, so `simp` applies
them as definitional rewrites and records no proof for them. The kernel then
re-checks each such step by unfolding `SymValV2.evalFrom` and comparing the
results. When an operand is a product with a large constant (`x * C`), that
comparison unfolds the arithmetic on the symbolic operand and exhausts the
kernel's time and memory budget (observed on `xxh3_avalanche`).

The lemmas below state the same equations through `evalBin` and `evalCast`
and are proved by rewriting, so `simp` records them as propositional steps
that the kernel checks by instantiation. Each is `@[simp]`, so a plain
`simp` reaches `valBinOp?` and `valIntCast?` on concrete values without
definitional steps. -/

/-- `SymValV2.binOp` evaluation, given its operands' evaluations. -/
@[expose] noncomputable def evalBin (op : BinOp) :
    Option Val → Option Val → Option Val
  | some lv, some rv => valBinOp? op lv rv
  | _, _ => none

/-- `SymValV2.intCast` evaluation, given its operand's evaluation. -/
@[expose] noncomputable def evalCast (ty : MirTy) : Option Val → Option Val
  | some v => valIntCast? ty v
  | none => none

@[simp] theorem evalFrom_binOp_eq (args : List Val) (base : MemoryState)
    (op : BinOp) (l r : SymValV2) :
    (SymValV2.binOp op l r).evalFrom args base =
      evalBin op (l.evalFrom args base) (r.evalFrom args base) := by
  rw [SymValV2.evalFrom_binOp]
  cases l.evalFrom args base <;> cases r.evalFrom args base <;> rfl

@[simp] theorem evalFrom_intCast_eq (args : List Val) (base : MemoryState)
    (ty : MirTy) (x : SymValV2) :
    (SymValV2.intCast ty x).evalFrom args base =
      evalCast ty (x.evalFrom args base) := by
  rw [SymValV2.evalFrom_intCast]
  cases x.evalFrom args base <;> rfl

@[simp] theorem evalBin_some (op : BinOp) (lv rv : Val) :
    evalBin op (some lv) (some rv) = valBinOp? op lv rv := by
  unfold evalBin
  rfl

@[simp] theorem evalCast_some (ty : MirTy) (v : Val) :
    evalCast ty (some v) = valIntCast? ty v := by
  unfold evalCast
  rfl

@[simp] theorem evalFrom_conc_eq (args : List Val) (base : MemoryState)
    (v : Val) : (SymValV2.conc v).evalFrom args base = some v := by
  rw [SymValV2.evalFrom_conc]

@[simp] theorem evalFrom_arg_zero (v : Val) (vs : List Val)
    (base : MemoryState) :
    (SymValV2.arg 0).evalFrom (v :: vs) base = some v := by
  rw [SymValV2.evalFrom_arg]
  rfl

@[simp] theorem evalFrom_arg_succ (i : Nat) (v : Val) (vs : List Val)
    (base : MemoryState) :
    (SymValV2.arg (i + 1)).evalFrom (v :: vs) base =
      (SymValV2.arg i).evalFrom vs base := by
  rw [SymValV2.evalFrom_arg, SymValV2.evalFrom_arg]
  rfl

end Anneal.FixedWidth

end
