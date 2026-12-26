-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetGetter

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

theorem valueBits {n : Nat} (fit : n < Retained.limit) :
    (BitVec.ofNat 128 n).toNat = n := bv_toNat_ofNat_of_lt (Nat.lt_trans fit (by decide))

theorem nonzero {j : Nat} (fit : j < Retained.limit) (positive : 0 < j) :
    evalBinOp .eq (usize j) (usize 0) = .ok (.bool false) := by
  have zero : 0 < Retained.limit := by decide
  rw [(evalBinOp_cmp_eq .isize false _ _).1, decodeScalar_unsigned_of_lt (small fit),
    decodeScalar_unsigned_of_lt (small zero), valueBits fit, valueBits zero]
  cases j with
  | zero => exact False.elim (Nat.not_lt_zero _ positive)
  | succ => rfl

theorem difference {a b result : Nat} (fit : a < Retained.limit) (sum : a = result + b) :
    evalBinOp .subWithOverflow (usize a) (usize b) = .ok (okVal result) := by
  have le : b ≤ a := by rw [sum]; exact Nat.le_add_left _ _
  have right : b < intWidthModulus .isize := Nat.lt_of_le_of_lt le fit
  have diff : result < intWidthModulus .isize := by
    rw [sum] at fit
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit
  rw [evalBinOp_subWithOverflow_unsigned_eq .isize (small fit) (small right),
    valueBits fit, valueBits right, decide_eq_false (Nat.not_lt_of_ge le), sum, Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt right), nat_add_mod_self_right, nat_mod_eq_of_lt diff]

theorem equal {d : Nat} {tys : List MirTy} {s : StateTb}
    {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {x y z : Val} {lhs rhs : Operand} {ty : MirTy}
    (left : evalPrimitiveOperandTb tys ls ts s lhs = .ok (x, ls₁, ts₁, s))
    (right : evalPrimitiveOperandTb tys ls₁ ts₁ s rhs = .ok (y, ls₂, ts₂, s))
    (compute : evalBinOp .eq x y = .ok z) :
    evalRvalueTb {} (some d) tys ls ts s ty (.binaryOp .eq lhs rhs) [] =
      .ok (z, .none, ls₂, ts₂, s) := by
  dsimp only [evalRvalueTb]
  rw [left]
  dsimp only
  rw [right]
  dsimp only
  rw [compute]

theorem unwrap (s : StateTb) (dst : Nat) {x : Nat} (fit : x < Retained.limit) :
    execCoreCallTb {} dst {} s (.optionUnwrap unsigned) [(.option unsigned,optionWord x)]
      [someTag] unsigned [] = (.ok (usize x) s.mem,.none,s) := by
  change tbUnwrapSome {} dst [] s unsigned (usize x) .none = _
  unfold tbUnwrapSome
  dsimp only
  rw [valid fit]
  rfl

end Removals
