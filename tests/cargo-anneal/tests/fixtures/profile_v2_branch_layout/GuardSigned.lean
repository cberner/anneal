-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditSigned

namespace GuardSigned
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open Anneal.InitLemmas Anneal.MirWp EditSigned

theorem le {a b : Int} (ha : -(2 ^ 63) ≤ a ∧ a < 2 ^ 63)
    (hb : -(2 ^ 63) ≤ b ∧ b < 2 ^ 63) :
    evalBinOp .le (signed a) (signed b) =
      .ok (.bool (decide (a ≤ b))) := by
  unfold signed
  rw [(evalBinOp_cmp_eq .isize true _ _).2.2.2.1, decode ha, decode hb]

variable {m n : Nat}

theorem ofNat_range (hn : n < 2 ^ 63) :
    -(2 ^ 63) ≤ Int.ofNat n ∧ Int.ofNat n < 2 ^ 63 :=
  ⟨int_negSucc_le_ofNat _ _, (int_ofNat_lt_iff _ _).mpr hn⟩

-- A smaller replacement frees space. Keep the negative difference
-- so the guard can compare it with the space left on the page.
theorem range (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) :
    -(2 ^ 63) ≤ Int.ofNat m - Int.ofNat n ∧
      Int.ofNat m - Int.ofNat n < 2 ^ 63 := by
  cases Nat.lt_or_ge m n with
  | inl h =>
    rw [int_ofNat_sub_of_lt h]
    have small := Nat.lt_of_le_of_lt (Nat.sub_le n m) hn
    exact ⟨(int_negSucc_le_negSucc_iff _ _).mpr
      (Nat.sub_le_sub_right (Nat.le_of_lt small) 1), int_negSucc_lt_ofNat _ _⟩
  | inr h =>
    rw [int_ofNat_sub_of_le h]
    exact ofNat_range (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm)

theorem sub (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) :
    evalBinOp .subWithOverflow (signed (Int.ofNat m)) (signed (Int.ofNat n)) =
      .ok (.tuple [signed (Int.ofNat m - Int.ofNat n), .bool false]) := by
  dsimp only [evalBinOp, signed]
  rw [decode (ofNat_range hm), decode (ofNat_range hn)]
  change evalArithOp .subWithOverflow .isize true
    (Int.ofNat m) (Int.ofNat n) = _
  dsimp only [evalArithOp]
  rw [ite_bool_false (b := false && _) rfl,
    ite_bool_false (b := true && false && _) rfl, truncateScalar_signed_eq]
  simp only [BinOp.isUnchecked, BinOp.isOverflowing, Bool.and_false,
    ite_bool_false rfl, ite_true, signed_overflow_flag_eq]
  have fits := range hm hn
  apply congrArg (fun b =>
    Except.ok (Val.tuple [signed (Int.ofNat m - Int.ofNat n), .bool b]))
  apply decide_eq_false
  intro h
  exact Or.elim h (int_not_lt_of_ge fits.1) (int_not_le_of_gt fits.2)

end GuardSigned
