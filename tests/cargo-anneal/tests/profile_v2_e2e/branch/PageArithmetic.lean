-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PageBits

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured

abbrev Long (n : Nat) := n < intWidthModulus .i64
abbrev long (n : Nat) := field .i64 n

theorem fits {w : IntWidth} {n : Nat} (h : n < intWidthModulus w) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus w :=
  by rw [bounded h]
     exact h

theorem shr_order {n : Nat} (h : Long n) :
    evalBinOp .shr (long n) (.scalar ⟨.i32,true,BitVec.ofNat 128 59⟩) =
      .ok (long (pgOrder n)) := by
  unfold long field
  have val := evalBinOp_shr_unsigned_of_decode_eq .i64 .i32 true
    (b₂ := BitVec.ofNat 128 59) (fits h) rfl
  rw [bounded h] at val
  refine val.trans ?_
  change Except.ok (long (n >>> 59)) = _
  rw [Nat.shiftRight_eq_div_pow]
  rfl

theorem shr_region {n : Nat} (h : Long n) :
    evalBinOp .shr (long n) (.scalar ⟨.i32,true,BitVec.ofNat 128 20⟩) =
      .ok (long (Nat.div n 1048576)) := by
  unfold long field
  have val := evalBinOp_shr_unsigned_of_decode_eq .i64 .i32 true
    (b₂ := BitVec.ofNat 128 20) (fits h) rfl
  rw [bounded h] at val
  refine val.trans ?_
  change Except.ok (long (n >>> 20)) = _
  rw [Nat.shiftRight_eq_div_pow]
  rfl

theorem high_ok {n : Nat} (small : Long n) : Long (Nat.div n 1048576) :=
  Nat.lt_of_le_of_lt (nat_div_le_self _ _) small

theorem mask_ok (n : Nat) : Long (pgMask n) :=
  Nat.lt_of_le_of_lt (mask_le n) (by decide)

theorem masked_ok (n : Nat) : Long (pgIndex n) :=
  Nat.lt_trans (index_lt n) (by decide)

theorem region_ok (n : Nat) : Long (pgRegion n) :=
  Nat.lt_trans (region_lt n) (by decide)

theorem shr_mask {n : Nat} (h : Long n) :
    evalBinOp .shr (long 1048575) (field .i8 (pgOrder n)) = .ok (long (pgMask n)) := by
  have lo := order_ok h
  have lt : pgOrder n < IntWidth.bitWidth .i64 := Nat.lt_trans (pg_order h) (by decide)
  unfold long field
  rw [evalBinOp_shr_unsigned_of_decode_eq .i64 .i8 false (by decide)
      (decodeScalar_unsigned_of_lt (fits lo)), bounded lo, nat_mod_eq_of_lt lt]
  change Except.ok (long (1048575 >>> pgOrder n)) = _
  rw [Nat.shiftRight_eq_div_pow]
  rfl

private theorem mask {x y z : Nat} (hx : Long x) (hy : Long y) (hz : Long z)
    (exactBits : Nat.land x y = z) :
    evalBinOp .bitAnd (long x) (long y) = .ok (long z) := by
  unfold long field
  rw [evalBinOp_bitAnd_eq .i64 false _ _ (fits hx) (fits hy), bounded hx, bounded hy,
    exactBits, truncateBits_of_toNat_lt (fits hz)]

theorem index_bits {n : Nat} (h : Long n) :
    evalBinOp .bitAnd (long n) (long (pgMask n)) = .ok (long (pgIndex n)) :=
  mask h (mask_ok n) (masked_ok n) (mask_index n)

theorem region_bits {n : Nat} (h : Long n) :
    evalBinOp .bitAnd (long (Nat.div n 1048576)) (long 1048575) = .ok (long (pgRegion n)) :=
  mask (high_ok h) (show 1048575 < intWidthModulus .i64 by decide) (region_ok n) (mask_region n)

theorem shift_lt {n : Nat} (h : Long n) :
    evalBinOp .lt (field .i8 (pgOrder n)) (field .i8 64) = .ok (.bool true) := by
  have lt : pgOrder n < 64 := Nat.lt_trans (pg_order h) (by decide)
  have ok := order_ok h
  change evalBinOp .lt (Anneal.MirSymExec.V2.ProgramExec.unsigned .i8
    (BitVec.ofNat 128 (pgOrder n))) (Anneal.MirSymExec.V2.ProgramExec.unsigned .i8
      (BitVec.ofNat 128 64)) = _
  rw [Anneal.MirSymExec.V2.ProgramExec.lt_unsigned (fits ok) (by decide), bounded ok,
    show (BitVec.ofNat 128 64).toNat = 64 from rfl, decide_eq_true lt]

theorem narrow {w : IntWidth} {n : Nat} (limit : n < intWidthModulus w) (large : Long n) :
    evalIntToIntCast (long n) (.int w false) = .ok (field w n) := by
  unfold long field
  rw [evalIntToIntCast_unsigned, bounded large, nat_mod_eq_of_lt large, nat_mod_eq_of_lt limit]

theorem binary {d : Nat} {tys : List MirTy} {s : StateTb}
    {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {op : BinOp} {x y z : Val} {lhs rhs : Operand} {ty : MirTy}
    (ok : op = .lt ∨ op = .shr ∨ op = .bitAnd)
    (left : evalPrimitiveOperandTb tys ls ts s lhs = .ok (x, ls₁, ts₁, s))
    (right : evalPrimitiveOperandTb tys ls₁ ts₁ s rhs = .ok (y, ls₂, ts₂, s))
    (compute : evalBinOp op x y = .ok z) :
    evalRvalueTb {} (some d) tys ls ts s ty (.binaryOp op lhs rhs) [] =
      .ok (z, .none, ls₂, ts₂, s) := by
  cases ok with
  | inl h =>
    subst op
    dsimp only [evalRvalueTb]
    rw [left]
    dsimp only
    rw [right]
    dsimp only
    rw [compute]
  | inr ok => cases ok <;> subst op <;>
    (dsimp only [evalRvalueTb]
     rw [left]
     dsimp only
     rw [right]
     dsimp only
     rw [compute])

theorem cast_field {s : StateTb} {d : Nat} {tys : List MirTy}
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {op : Operand} {n : Nat} {w : IntWidth}
    (arg : evalOperandToSlotTb tys ls ts s op = .ok (.int .i64 false, some (long n), .none, ls', ts', s))
    (limit : n < intWidthModulus w) (large : Long n) :
    evalRvalueTb {} (some d) tys ls ts s (.int w false)
      (.cast .intToInt op (.int w false)) [] = .ok (field w n, .none, ls', ts', s) := by
  have same : MirTy.beq (.int w false) (.int w false) = true := by cases w <;> rfl
  dsimp only [evalRvalueTb]
  rw [arg]
  dsimp only
  rw [same]
  rw [narrow limit large]
  rfl

end Branch
