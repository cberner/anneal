-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadBase

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


/-- All comparisons made by sufficient_insert_inplace_space are unsigned. -/
abbrev integer (w : IntWidth) (n : Nat) := Val.scalar ⟨w,false,BitVec.ofNat 128 n⟩

private theorem sameBit {p q : Prop} [Decidable p] [Decidable q] (same : p ↔ q) :
    decide p = decide q := by
  cases eq : decide q with
  | true => exact decide_eq_true (same.mpr (of_decide_eq_true eq))
  | false => exact decide_eq_false (fun h => of_decide_eq_false eq (same.mp h))

theorem greater {n m : Nat} {w : IntWidth}
    (a : Fits n) (b : Fits m) (na : n < intWidthModulus w) (mb : m < intWidthModulus w) :
    evalBinOp .gt (integer w n) (integer w m) = .ok (.bool (decide (m < n))) := by
  have va : (BitVec.ofNat 128 n).toNat < intWidthModulus w := by rw [a.bits]; exact na
  have vb : (BitVec.ofNat 128 m).toNat < intWidthModulus w := by rw [b.bits]; exact mb
  rw [(evalBinOp_cmp_eq w false _ _).2.2.2.2.1,decodeScalar_unsigned_of_lt va,
    decodeScalar_unsigned_of_lt vb,a.bits,b.bits]
  exact congrArg (fun x => Except.ok (Val.bool x)) (sameBit (int_ofNat_lt_iff m n))

theorem less {n m : Nat} (a : Fits n) (b : Fits m) :
    evalBinOp .lt (usize n) (usize m) = .ok (.bool (decide (n < m))) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.1,decodeScalar_unsigned_of_lt a.encoded,
    decodeScalar_unsigned_of_lt b.encoded,a.bits,b.bits]
  exact congrArg (fun x => Except.ok (Val.bool x)) (sameBit (int_ofNat_lt_iff n m))

theorem leq {n m : Nat} (a : Fits n) (b : Fits m) :
    evalBinOp .le (usize n) (usize m) = .ok (.bool (decide (n ≤ m))) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.1,decodeScalar_unsigned_of_lt a.encoded,
    decodeScalar_unsigned_of_lt b.encoded,a.bits,b.bits]
  exact congrArg (fun x => Except.ok (Val.bool x)) (sameBit (int_ofNat_le_iff n m))

theorem geq {n m : Nat} (a : Fits n) (b : Fits m) :
    evalBinOp .ge (usize n) (usize m) = .ok (.bool (decide (m ≤ n))) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.2.2,decodeScalar_unsigned_of_lt a.encoded,
    decodeScalar_unsigned_of_lt b.encoded,a.bits,b.bits]
  exact congrArg (fun x => Except.ok (Val.bool x)) (sameBit (int_ofNat_le_iff m n))

theorem compare {d : Nat} {s : StateTb} {ls ls₁ ls₂ : List LocalSlot}
    {ts ts₁ ts₂ : List TbTagVal} {op : BinOp} {x y : Val} {b : Bool}
    {lhs rhs : Operand} {ty : MirTy} {vt : List VTableDesc} {tys : List MirTy}
    (ok : op = .lt ∨ op = .gt ∨ op = .le)
    (left : evalPrimitiveOperandTb tys ls ts s lhs = .ok (x,ls₁,ts₁,s))
    (right : evalPrimitiveOperandTb tys ls₁ ts₁ s rhs = .ok (y,ls₂,ts₂,s))
    (test : evalBinOp op x y = .ok (.bool b)) :
    evalRvalueTb {} (some d) tys ls ts s ty (.binaryOp op lhs rhs) vt =
      .ok (.bool b,.none,ls₂,ts₂,s) := by
  cases ok <;> first | subst op | (rename_i oo; cases oo <;> subst op)
  all_goals
    (dsimp only [evalRvalueTb]
     rw [left]
     dsimp only
     rw [right]
     dsimp only
     rw [test])

end Insert
