-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RootInput

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState

open Anneal.NatBitwise

abbrev long (n : Nat) := field .i64 n
abbrev cut (n : Nat) := Nat.mod n 1048576
abbrev top5 (n : Nat) := Nat.mod n 32
abbrev region (r : Nat) := cut r * 1048576
abbrev order (o : Nat) := top5 o * 576460752303423488
abbrev row (r i : Nat) := cut i + region r
abbrev packed (r i o : Nat) := row r i + order o

theorem fits {w : IntWidth} {n : Nat} (h : Fits w n) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus w :=
  by rw [bounded h]
     exact h

theorem short64 {n : Nat} (h : Short n) : Long n := Nat.lt_trans h (by decide)
theorem byte64 {n : Nat} (h : Octet n) : Long n := Nat.lt_trans h (by decide)

theorem cut_ok (x : Nat) : cut x < 1048576 := Nat.mod_lt _ (by decide)
theorem top_ok (x : Nat) : top5 x < 32 := Nat.mod_lt _ (by decide)
theorem cut64 (x : Nat) : Long (cut x) := Nat.lt_trans (cut_ok x) (by decide)
theorem top64 (x : Nat) : Long (top5 x) := Nat.lt_trans (top_ok x) (by decide)

theorem region_ok (r : Nat) : region r ≤ 1048575 * 1048576 :=
  Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (cut_ok r))
theorem order_ok (o : Nat) : order o ≤ 31 * 576460752303423488 :=
  Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (top_ok o))
theorem region64 (r : Nat) : Long (region r) := Nat.lt_of_le_of_lt (region_ok r) (by decide)
theorem order64 (o : Nat) : Long (order o) := Nat.lt_of_le_of_lt (order_ok o) (by decide)
theorem row_ok (r i : Nat) : row r i < 576460752303423488 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt_succ (cut_ok i)) (region_ok r)) (by decide)
theorem row64 (r i : Nat) : Long (row r i) := Nat.lt_trans (row_ok r i) (by decide)
theorem packed_ok (r i o : Nat) : Long (packed r i o) :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt_succ (row_ok r i)) (order_ok o)) (by decide)

-- The two inputs have disjoint bit ranges. Consequently the OR used
-- by the implementation computes the sum in the public specification.
theorem join {a : Nat} (b k : Nat) (h : a < Nat.pow 2 k) :
    Nat.lor a (b * Nat.pow 2 k) = a + b * Nat.pow 2 k := by
  have low : Nat.land (Nat.pow 2 k - 1) a = a := by
    rw [land_comm,land_two_pow_sub_one_eq_mod,nat_mod_eq_of_lt h]
  have high : Nat.land (b * Nat.pow 2 k) (Nat.pow 2 k - 1) = 0 := by
    rw [land_two_pow_sub_one_eq_mod,nat_mul_mod_left]
  have no : Nat.land a (b * Nat.pow 2 k) = 0 := by
    rw [land_comm,← low,← land_assoc,high,land_zero_left]
  have result := lor_add_land a (b * Nat.pow 2 k)
  rw [no,Nat.add_zero] at result
  exact result

private theorem mask {x y z : Nat} (hx : Long x) (hy : Long y) (hz : Long z)
    (exactBits : Nat.land x y = z) :
    evalBinOp .bitAnd (long x) (long y) = .ok (long z) := by
  unfold long field
  rw [evalBinOp_bitAnd_eq .i64 false _ _ (fits hx) (fits hy), bounded hx, bounded hy,
    exactBits, truncateBits_of_toNat_lt (fits hz)]

theorem trim {x : Nat} (hx : Long x) :
    evalBinOp .bitAnd (long 1048575) (long x) = .ok (long (cut x)) := by
  refine mask (by decide) hx (cut64 x) ?_
  rw [land_comm]
  exact land_two_pow_sub_one_eq_mod x 20

theorem trim_order {x : Nat} (hx : Long x) :
    evalBinOp .bitAnd (long 31) (long x) = .ok (long (top5 x)) := by
  refine mask (by decide) hx (top64 x) ?_
  rw [land_comm]
  exact land_two_pow_sub_one_eq_mod x 5

private theorem blend {x y z : Nat} (hx : Long x) (hy : Long y) (hz : Long z)
    (exactBits : Nat.lor x y = z) :
    evalBinOp .bitOr (long x) (long y) = .ok (long z) := by
  unfold long field
  rw [evalBinOp_bitOr_eq .i64 false _ _ (fits hx) (fits hy), bounded hx, bounded hy,
    exactBits, truncateBits_of_toNat_lt (fits hz)]

theorem add_region (r i : Nat) :
    evalBinOp .bitOr (long (cut i)) (long (region r)) = .ok (long (row r i)) :=
  blend (cut64 i) (region64 r) (row64 r i) (join (cut r) 20 (cut_ok i))

theorem add_order (r i o : Nat) :
    evalBinOp .bitOr (long (row r i)) (long (order o)) = .ok (long (packed r i o)) :=
  blend (row64 r i) (order64 o) (packed_ok r i o) (join (top5 o) 59 (row_ok r i))

abbrev amount (n : Nat) : Val := .scalar ⟨.i32,true,BitVec.ofNat 128 n⟩

theorem shift_region (r : Nat) :
    evalBinOp .shl (long (cut r)) (amount 20) = .ok (long (region r)) := by
  unfold long field amount
  rw [evalBinOp_shl_unsigned_signed_rhs_eq .i64 .i32 (fits (cut64 r)) (by decide),
    bounded (cut64 r)]
  change Except.ok (long (Nat.mod (cut r <<< 20) (intWidthModulus .i64))) = _
  rw [Nat.shiftLeft_eq]
  exact congrArg (fun n => Except.ok (long n)) (nat_mod_eq_of_lt (region64 r))

theorem shift_order (o : Nat) :
    evalBinOp .shl (long (top5 o)) (amount 59) = .ok (long (order o)) := by
  unfold long field amount
  rw [evalBinOp_shl_unsigned_signed_rhs_eq .i64 .i32 (fits (top64 o)) (by decide),
    bounded (top64 o)]
  change Except.ok (long (Nat.mod (top5 o <<< 59) (intWidthModulus .i64))) = _
  rw [Nat.shiftLeft_eq]
  exact congrArg (fun n => Except.ok (long n)) (nat_mod_eq_of_lt (order64 o))

theorem binary {d : Nat} {tys : List MirTy} {s : StateTb}
    {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {op : BinOp} {x y z : Val} {lhs rhs : Operand} {ty : MirTy}
    (ok : op = .bitOr ∨ op = .shl ∨ op = .bitAnd)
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

end Branch
