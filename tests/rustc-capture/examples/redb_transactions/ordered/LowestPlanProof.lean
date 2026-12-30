-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestPlanClient

namespace MVCC.LowestPlan
open BitmapOps Buddy
open MergePlan (Region)
open RegionLimits (Valid)

variable {r : Region} {a b c : Grid} {z d n : Nat} {p q : M1.Page} {ts : List Turn}

theorem scaled (le : d ≤ p.order) : index d p * 2 ^ d = p.start := by
  rw [index, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel le]
  rfl

theorem compare (lo : d ≤ p.order) (hi : d ≤ q.order) :
    index d p < index d q ↔ p.start < q.start := by
  rw [← scaled lo, ← scaled hi]
  exact ⟨fun h => Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _),
    fun h => Nat.lt_of_not_ge fun ge => Nat.not_le_of_lt h (Nat.mul_le_mul_right _ ge)⟩

theorem count (past : Ranked r a z d n p b ts) (t : Turn) :
    (ts ++ [t]).length = n + 1 - d + 1 := by
  rw [List.length_append, past.count, Nat.succ_sub (Nat.le_trans past.low past.high)]
  rfl

theorem back (ok : Valid r b p) :
    BitmapPool.Give b p (MergePlan.free r b p).grid ∧
    RegionLimits.Contains r p.region (MergePlan.free r b p).grid :=
  ⟨(MergePlan.law.1 _ _ _ ok.size).give, (RegionLimits.law _ _ _ ok).2.1⟩

theorem ranked (race : Race r a z d n p b ts) : Ranked r a z d n p b ts := by
  induction race with
  | @first l i ok found =>
    obtain ⟨picked, room⟩ := (TakePlan.law _ _ _ _ _ ok).2.1.reserved i found
    refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, room, scaled (Nat.le_refl _), ?_,
      d, Nat.le_refl d, .initial picked⟩
    rw [Nat.sub_self]
    rfl
  | @miss n p b past l _ _ _ _ ih =>
    obtain ⟨k, le, track⟩ := ih.rank
    exact ⟨ih.region, ih.low, Nat.le_succ_of_le ih.high, ih.valid, ih.scale,
      count ih _, k, Nat.le_succ_of_le le, track⟩
  | @improve n p b past l j _ _ ok found wins ih =>
    obtain ⟨picked, room⟩ := (TakePlan.law _ _ _ _ _ ok).2.1.reserved j found
    have released := back (p := p) (r := r)
      (b := (TakePlan.take r b z (n+1) l).grid)
      ⟨ih.valid.size, by rw [ih.region]; exact room.free⟩
    obtain ⟨k, le, track⟩ := ih.rank
    have low := Nat.le_succ_of_le (Nat.le_trans ih.low ih.high)
    exact ⟨rfl, low, Nat.le_refl _, ⟨room.size, ih.region ▸ released.2⟩,
      scaled low, count ih _, _, Nat.le_refl _, .improve track (Nat.lt_succ_of_le le)
        picked wins released.1⟩
  | @retain n p b past l j _ _ ok found loses ih =>
    obtain ⟨picked, room⟩ := (TakePlan.law _ _ _ _ _ ok).2.1.reserved j found
    have released := back room
    obtain ⟨k, le, track⟩ := ih.rank
    exact ⟨ih.region, ih.low, Nat.le_succ_of_le ih.high,
      ⟨ih.valid.size, by rw [ih.region]; exact released.2⟩, ih.scale, count ih _, _,
      Nat.le_refl _, .retain track (Nat.lt_succ_of_le le) picked loses released.1⟩

theorem leftIndex (le : d ≤ n) (z i) :
    index d (left z i n) = index d (whole z i n) := by
  change i * 2 * 2 ^ (n - d) = i * 2 ^ (n + 1 - d)
  rw [Nat.succ_sub le, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2]

theorem split (b : Grid) (z i) (le : d ≤ n) :
    ∃ c, Reservation.Split b ⟨z, i, n⟩ c ⟨z, index d ⟨z, i, n⟩, d⟩ := by
  induction le generalizing b i with
  | refl =>
    simp only [index, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    exact ⟨_, .done⟩
  | @step n le ih =>
    obtain ⟨c, cut⟩ := ih (BitmapOps.put b (right z i n) false) (i * 2)
    change ∃ c, Reservation.Split b (whole z i n) c ⟨z, index d (whole z i n), d⟩
    rw [← leftIndex le]
    exact ⟨_, .divide cut⟩

theorem splitResult (fit : Valid r b p) (cut : Reservation.Split b p c q) :
    q.start = p.start ∧ Valid r c q := by
  induction cut with
  | done => exact ⟨rfl, fit⟩
  | divide _ ih =>
    obtain ⟨same, valid⟩ := ih (TakePlan.halve fit)
    exact ⟨same.trans (start_eq _ _ _), valid⟩

theorem law : Law := by
  refine ⟨fun _ _ _ => compare, fun _ _ _ _ _ _ _ _ => ranked, ?_⟩
  intro r a z d p b ts race
  have ok := ranked race
  constructor
  · have region := ok.region
    subst z
    exact split b p.region p.index ok.low
  · intro c i cut
    obtain ⟨same, fit⟩ := splitResult ok.valid cut
    obtain ⟨_, _, history⟩ := ok.rank
    exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2))
      (same.trans ok.scale.symm), fit, .lowest history cut⟩

end MVCC.LowestPlan
