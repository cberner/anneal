-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageListClient
import TableCodeProof
import Init.Data.Nat.Bitwise.Lemmas

namespace MVCC.PageListCodec

theorem iterator : Iterator := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem fields : Fields := ⟨rfl, rfl, rfl⟩

theorem mask (bits d : Nat) : (2 ^ bits - 1) >>> d = 2 ^ (bits - d) - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.shiftRight_succ, ih, ← Nat.sub_sub]
    cases bits - d with
    | zero => rfl
    | succ k =>
      rw [Nat.succ_sub_one, Nat.pow_succ]
      have pos := Nat.two_pow_pos k
      apply Nat.div_eq_of_lt_le
      · rw [Nat.sub_mul, Nat.one_mul]
        exact Nat.sub_le_sub_left (by decide : 1 ≤ 2) _
      · rw [Nat.sub_add_cancel pos]
        exact Nat.sub_lt (Nat.mul_pos pos (by decide)) (by decide)

-- After shifting this mask, bit zero tells whether the requested
-- position was in range. Use the same induction as for decoding.
theorem lowBits (n bits : Nat) : n &&& (2 ^ bits - 1) = n % 2 ^ bits := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Bool.and_comm]
  have present : (2 ^ bits - 1).testBit i = decide (i < bits) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, mask]
    cases Nat.lt_or_ge i bits with
    | inr ge =>
      rw [Nat.sub_eq_zero_of_le ge, decide_eq_false (Nat.not_lt_of_ge ge)]
      rfl
    | inl lt =>
      rw [decide_eq_true lt]
      have pos := Nat.sub_pos_of_lt lt
      cases e : bits - i with
      | zero => rw [e] at pos; exact False.elim (Nat.not_lt_zero _ pos)
      | succ k =>
        have eq : 2 ^ (k + 1) - 1 = (2 ^ k - 1) * 2 + 1 := by
          rw [Nat.pow_succ, Nat.sub_mul, Nat.one_mul, Nat.sub_add_eq _ 1 1,
            Nat.sub_add_cancel (Nat.le_sub_of_add_le
              (Nat.mul_le_mul_right 2 (Nat.two_pow_pos k)))]
        rw [eq, Nat.mul_add_mod_self_right]
        rfl
  rw [present]

theorem normalized (n : Nat) : normalize n = Pages.canonical n := by
  have region : (n >>> 20) &&& 1048575 = (n / 1048576) % 1048576 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lowBits _ 20
  have index (d : Nat) :
      n &&& (1048575 >>> d) = n % (1048575 / 2 ^ d + 1) := by
    change n &&& ((2 ^ 20 - 1) >>> d) = n % ((2 ^ 20 - 1) / 2 ^ d + 1)
    rw [← Nat.shiftRight_eq_div_pow, mask,
      Nat.sub_add_cancel (Nat.two_pow_pos _), lowBits]
  dsimp only [normalize]
  rw [region, index, Nat.shiftRight_eq_div_pow]
  rfl

theorem list (count : Nat) (bs : Blob) :
    (chunks count bs).length = count ∧ ∀ i, i < count →
      (chunks count bs)[i]? = some (Pages.canonical (word 8 (bs.drop (8 * i)))) := by
  induction count generalizing bs with
  | zero => exact ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    rw [chunks]
    refine ⟨congrArg Nat.succ (ih _).1, ?_⟩
    intro i lt
    cases i with
    | zero => rw [List.getElem?_cons_zero, normalized]; rfl
    | succ i =>
      rw [List.getElem?_cons_succ, (ih _).2 i (Nat.lt_of_succ_lt_succ lt),
        List.drop_drop, Nat.mul_succ, Nat.add_comm 8]

theorem law : Law := by
  refine ⟨iterator, fields, TableCode.keys, normalized, list, ?_⟩
  intro bs
  unfold pages
  dsimp only
  split
  · rename_i room
    refine ⟨⟨(fun h => by cases h), fun h => False.elim (Nat.not_lt_of_ge room h)⟩,
      ?_⟩
    intro xs eq
    cases eq
    exact ⟨(list _ _).1, by rw [(list _ _).1]; exact room⟩
  · rename_i short
    exact ⟨⟨fun _ => Nat.lt_of_not_le short, fun _ => rfl⟩, fun _ h => by cases h⟩

end MVCC.PageListCodec
