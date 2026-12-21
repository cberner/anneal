-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Core.BitVecMirBridge

public section

/-!
# Unsigned words in specifications

Use `U64` and `U128` for the two word sizes. Operations retain the input
width unless their name specifies a conversion. Shift counts wrap like
Rust's wrapping shifts. A checked shift still needs its own range proof.
-/
namespace Anneal.Word

open Trusted.MirAst Trusted.MirSemantics Anneal.Core Anneal.MirWp

abbrev U64 := BitVec 64
abbrev U128 := BitVec 128
abbrev Bits (w : IntWidth) := BitVec (8 * w.byteSize)

@[expose] def wrappingAdd {n : Nat} (x y : BitVec n) := x + y
@[expose] def wrappingSub {n : Nat} (x y : BitVec n) := x - y
@[expose] def wrappingMul {n : Nat} (x y : BitVec n) := BitVec.mul x y
@[expose] def xor {n : Nat} (x y : BitVec n) := BitVec.xor x y
@[expose] def shr {n : Nat} (x : BitVec n) (k : Nat) := BitVec.ushr x (Nat.mod k n)
@[expose] def shl {n : Nat} (x : BitVec n) (k : Nat) := BitVec.shl x (Nat.mod k n)
@[expose] def xorShift {n : Nat} (x : BitVec n) (k : Nat) := xor x (shr x k)

@[expose] def rotateLeft {n : Nat} (x : BitVec n) (k : Nat) : BitVec n :=
  let r := Nat.mod k n
  BitVec.ofNat n (if Nat.beq r 0 then x.toNat else
    Nat.lor (Nat.shiftLeft x.toNat r) (Nat.shiftRight x.toNat (n - r)))

@[expose] def widen (x : U64) : U128 := BitVec.setWidth 128 x
@[expose] def low (x : U128) : U64 := BitVec.setWidth 64 x
@[expose] def high (x : U128) : U64 := low (shr x 64)
@[expose] def mulWide (x y : U64) : U128 := wrappingMul (widen x) (widen y)

/-- The byte lists have lengths eight and sixteen respectively. -/
abbrev toLeBytes64 := LeBytes.u64ToLeBytes
abbrev toLeBytes128 := LeBytes.u128ToLeBytes
/-- Decode modulo the word width. Require the exact byte count to model a
Rust array. -/
abbrev fromLeBytes64 := LeBytes.u64FromLeBytes
abbrev fromLeBytes128 := LeBytes.u128FromLeBytes

@[expose] def swapBytes {n : Nat} (x : BitVec n) : BitVec n :=
  BitVec.ofNat n (LeBytes.fromBeBytes (LeBytes.toLeBytesAux (Nat.div n 8) x.toNat))

@[simp] theorem roundtrip64 (x : U64) : fromLeBytes64 (toLeBytes64 x) = x :=
  LeBytes.u64FromLeBytes_u64ToLeBytes x

@[simp] theorem roundtrip128 (x : U128) : fromLeBytes128 (toLeBytes128 x) = x :=
  LeBytes.u128FromLeBytes_u128ToLeBytes x

@[simp] theorem widen_toNat (x : U64) : (widen x).toNat = x.toNat := rfl

@[simp] theorem mulWide_toNat (x y : U64) :
    (mulWide x y).toNat = x.toNat * y.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left x.toNat (Nat.le_of_lt y.isLt))
    (Nat.mul_lt_mul_of_pos_right x.isLt (by decide : 0 < Nat.pow 2 64)))

/-- The canonical, zero-extended representation used in captured MIR. -/
@[expose] noncomputable def val (w : IntWidth) (x : Bits w) : Val :=
  .scalar (bvToScalar w false x)

@[simp] theorem check (w : IntWidth) (x : Bits w) :
    checkValV2 (val w x) (.int w false) = true :=
  checkVal_bvToScalar w false x

@[simp] theorem eval_add (w : IntWidth) (x y : Bits w) :
    evalBinOp .add (val w x) (val w y) = .ok (val w (wrappingAdd x y)) :=
  evalBinOp_add_eq_add w false x y

@[simp] theorem eval_sub (w : IntWidth) (x y : Bits w) :
    evalBinOp .sub (val w x) (val w y) = .ok (val w (wrappingSub x y)) :=
  evalBinOp_sub_eq_sub w false x y

@[simp] theorem eval_mul (w : IntWidth) (x y : Bits w) :
    evalBinOp .mul (val w x) (val w y) = .ok (val w (wrappingMul x y)) :=
  evalBinOp_mul_eq_mul w false x y

@[simp] theorem eval_bitXor (w : IntWidth) (x y : Bits w) :
    evalBinOp .bitXor (val w x) (val w y) = .ok (val w (xor x y)) :=
  evalBinOp_bitXor_eq_xor w false x y

@[simp] theorem eval_shl (w r : IntWidth) (x : Bits w) (y : Bits r) :
    evalBinOp .shl (val w x) (val r y) = .ok (val w (shl x y.toNat)) :=
  evalBinOp_shl_unsigned_eq_shl w r x y

@[simp] theorem eval_shr (w r : IntWidth) (x : Bits w) (y : Bits r) :
    evalBinOp .shr (val w x) (val r y) = .ok (val w (shr x y.toNat)) :=
  evalBinOp_shr_unsigned_eq_ushr w r x y

@[simp] theorem eval_widen (x : U64) :
    evalIntToIntCast (val .i64 x) (.int .i128 false) = .ok (val .i128 (widen x)) :=
  evalIntToIntCast_unsigned_eq_setWidth .i64 .i128 false x

@[simp] theorem eval_low (x : U128) :
    evalIntToIntCast (val .i128 x) (.int .i64 false) = .ok (val .i64 (low x)) :=
  evalIntToIntCast_unsigned_eq_setWidth .i128 .i64 false x

private theorem width_le (w : IntWidth) : 8 * w.byteSize ≤ 128 := by
  rw [← intWidth_bitWidth_eq_eight_mul]
  exact intWidth_bitWidth_le_128 w

/-- The untyped shift amounts in MIR default to i32. -/
theorem eval_shr_i32 (w : IntWidth) (x : Bits w) (k : BitVec 128)
    (hk : k.toNat < intWidthHalfModulus .i32) :
    evalBinOp .shr (val w x) (.scalar ⟨.i32, true, k⟩) =
      .ok (val w (shr x k.toNat)) := by
  have h := toNat_bvZeroExtend_of_le (width_le w) x
  have hx : (bvZeroExtend 128 x).toNat < intWidthModulus w := by
    rw [h, intWidthModulus_eq_pow_eight]
    exact x.isLt
  unfold val bvToScalar
  rw [evalBinOp_shr_unsigned_signed_rhs_eq w .i32 hx hk, h,
    intWidth_bitWidth_eq_eight_mul]
  rfl

private theorem pack (w : IntWidth) (n : Nat) :
    truncateBits w (BitVec.ofNat 128 n) =
      bvZeroExtend 128 (BitVec.ofNat (8 * w.byteSize) n) := by
  have he : BitVec.ofNat 128 n = bvOfInt 128 (Int.ofNat n) :=
    BitVec.eq_of_toNat_eq (toNat_bvOfInt_ofNat 128 n).symm
  apply BitVec.eq_of_toNat_eq
  rw [he, toNat_truncateBits_bvOfInt_ofNat, toNat_bvZeroExtend_of_le (width_le w)]
  rfl

@[simp] theorem eval_rotateLeft (w : IntWidth) (m : MemoryState)
    (x : Bits w) (k : BitVec 32) :
    execCoreContractOpInfallible m (.numRotateLeft w false)
      [(.int w false, val w x), (.int .i32 false, val .i32 k)] (.int w false) =
      .ok (val w (rotateLeft x k.toNat), m) := by
  have hw : (!IntWidth.beq w w || !(false == false) ||
      !MirTy.beq (.int w false) (.int w false)) = false := by cases w <;> rfl
  dsimp only [val, bvToScalar, execCoreContractOpInfallible]
  rw [hw, ite_eq_right (by decide : ¬ false = true)]
  rw [truncateBits_bvZeroExtend w, truncateBits_bvZeroExtend .i32 k,
    toNat_bvZeroExtend_of_le (width_le w) x,
    toNat_bvZeroExtend_of_le (width_le .i32) k,
    intWidth_bitWidth_eq_eight_mul, pack]
  rfl

private theorem swap_eq (w : IntWidth) (x : Bits w) :
    BitVec.ofNat (8 * w.byteSize) (swapBytesBits w x.toNat) = swapBytes x := by
  have h (n : Nat) (y : BitVec (n * 8)) :
      decodeUInt .big (encodeUInt .little n y.toNat) =
        LeBytes.fromBeBytes (LeBytes.toLeBytes n y) := by
    rw [encodeUInt_little_eq_toLeBytes n y, decodeUInt_big_eq_fromBeBytes]
  cases w with
  | i8 => exact congrArg (BitVec.ofNat 8) (h 1 x)
  | i16 => exact congrArg (BitVec.ofNat 16) (h 2 x)
  | i32 => exact congrArg (BitVec.ofNat 32) (h 4 x)
  | i64 | isize => exact congrArg (BitVec.ofNat 64) (h 8 x)
  | i128 => exact congrArg (BitVec.ofNat 128) (h 16 x)

@[simp] theorem eval_swapBytes (w : IntWidth) (m : MemoryState) (x : Bits w) :
    execCoreContractOpInfallible m (.numSwapBytes w false)
      [(.int w false, val w x)] (.int w false) = .ok (val w (swapBytes x), m) := by
  have hw : (!IntWidth.beq w w || !(false == false) ||
      !MirTy.beq (.int w false) (.int w false)) = false := by cases w <;> rfl
  dsimp only [val, bvToScalar, execCoreContractOpInfallible]
  rw [hw, ite_eq_right (by decide : ¬ false = true)]
  rw [truncateBits_bvZeroExtend w, toNat_bvZeroExtend_of_le (width_le w) x,
    pack, swap_eq]

@[simp] theorem encode_le64 (x : U64) :
    encodeUInt .little 8 x.toNat = (toLeBytes64 x).map UInt8.ofBitVec :=
  encodeUInt_little_eq_toLeBytes 8 x

@[simp] theorem encode_le128 (x : U128) :
    encodeUInt .little 16 x.toNat = (toLeBytes128 x).map UInt8.ofBitVec :=
  encodeUInt_little_eq_toLeBytes 16 x

@[simp] theorem decode_le64 (bs : List (BitVec 8)) :
    BitVec.ofNat 64 (decodeUInt .little (bs.map UInt8.ofBitVec)) = fromLeBytes64 bs :=
  congrArg (BitVec.ofNat 64) (decodeUInt_little_eq_fromLeBytes bs)

@[simp] theorem decode_le128 (bs : List (BitVec 8)) :
    BitVec.ofNat 128 (decodeUInt .little (bs.map UInt8.ofBitVec)) = fromLeBytes128 bs :=
  congrArg (BitVec.ofNat 128) (decodeUInt_little_eq_fromLeBytes bs)

end Anneal.Word

end
