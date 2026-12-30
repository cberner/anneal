-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FileGrowthClient

namespace MVCC.FileGrowth

variable {f : Format} {x y : Layout} {k : Nat}

theorem split (f : Format) (n : Nat) (pos : 0 < f.capacity) :
    (calculate f n).slots f = n ∧ (calculate f n).tail < f.capacity := by
  refine ⟨?_, Nat.mod_lt _ pos⟩
  change n / f.capacity * f.capacity + n % f.capacity = n
  rw [Nat.add_comm, Nat.mod_add_div']

theorem columns (ok : x.proper f) (n : Nat) :
    x.count ≤ n ↔ x.slots f ≤ n * f.capacity := by
  have cap := Nat.lt_of_le_of_lt (Nat.zero_le _) ok.2
  unfold Layout.count Layout.slots
  split
  · rename_i zero
    rw [zero, Nat.add_zero]
    exact (Nat.mul_le_mul_right_iff cap).symm
  · rename_i nonzero
    constructor
    · intro le
      have bound := Nat.mul_le_mul_right f.capacity le
      rw [Nat.succ_mul] at bound
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt ok.2) _) bound
    · intro bound
      have lt : x.full * f.capacity < x.full * f.capacity + x.tail :=
        Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero nonzero)
      exact Nat.lt_of_not_ge fun ge =>
        Nat.not_le_of_lt lt (Nat.le_trans bound (Nat.mul_le_mul_right _ ge))

-- Either at least two blocks are added, or the extension includes
-- an entire new region. The latter suffices even for a block as big
-- as that region.
def Room (f : Format) (x : Layout) (k n : Nat) :=
  x.slots f + 2 ^ k * 2 ≤ n ∨
    ∃ r, x.slots f ≤ r * f.capacity ∧ (r + 1) * f.capacity ≤ n

theorem room (ok : x.proper f) (k : Nat) : Room f x k (target f x k) := by
  unfold target route
  split
  · exact .inl (Nat.le_max_right _ _)
  split
  · rename_i empty
    refine .inr ⟨x.full, ?_, Nat.le_refl _⟩
    rw [Layout.slots, empty, Nat.add_zero]
    exact Nat.le_refl _
  split
  · rename_i fits
    have sum : x.tail + 2 ^ k * 2 ≤ f.capacity := by
      rw [Nat.mul_comm (2 ^ k), Nat.add_comm]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt fits) _)
        (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_lt ok.2)))
    apply Or.inl
    rw [Layout.slots, Nat.add_assoc, demand, Nat.succ_mul]
    exact Nat.add_le_add_left sum _
  · refine .inr ⟨x.full + 1, ?_, Nat.le_refl _⟩
    rw [Layout.slots, Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.le_of_lt ok.2) _

theorem increases (fits : 2 ^ k ≤ f.capacity) {n : Nat} (extra : Room f x k n) :
    x.slots f < n := by
  rcases extra with twice | ⟨r, start, endAt⟩
  · have positive : 0 < 2 ^ k * 2 := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right positive) twice
  · rw [Nat.succ_mul] at endAt
    exact Nat.lt_of_le_of_lt start (Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) fits)) endAt)

-- Split an aligned global index into its region and local index.
-- Divisibility keeps the final page of a block inside that region.
theorem localIndex {t : Nat} (fits : 2 ^ k ≤ f.capacity)
    (aligned : 2 ^ k ∣ f.capacity) (left : x.slots f ≤ t * 2 ^ k)
    (right : (t + 1) * 2 ^ k ≤ y.slots f) :
    ∃ p, p.order = k ∧ Extension f x y p := by
  let blocks := f.capacity / 2 ^ k
  have full : blocks * 2 ^ k = f.capacity := Nat.div_mul_cancel aligned
  have pos : 0 < blocks :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
      (by rw [Nat.one_mul]; exact fits)
  have index : t / blocks * f.capacity + t % blocks * 2 ^ k = t * 2 ^ k := by
    rw [← full, ← Nat.mul_assoc, ← Nat.add_mul, Nat.add_comm, Nat.mod_add_div']
  refine ⟨⟨t / blocks, t % blocks, k⟩, rfl, ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mod_lt t pos)) (Nat.le_of_eq full)
  · exact Nat.le_trans left (Nat.le_of_eq index.symm)
  · change t / blocks * f.capacity + (t % blocks + 1) * 2 ^ k ≤ y.slots f
    rw [Nat.succ_mul, ← Nat.add_assoc, index, ← Nat.succ_mul]
    exact right

theorem space (fits : 2 ^ k ≤ f.capacity) (extra : Room f x k (y.slots f))
    (aligned : 2 ^ k ∣ f.capacity) :
    ∃ p, p.order = k ∧ Extension f x y p := by
  rcases extra with twice | ⟨r, start, endAt⟩
  · apply localIndex (t := x.slots f / 2 ^ k + 1) fits aligned
    · exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mp
        (Nat.lt_succ_self _))
    · rw [Nat.succ_mul, Nat.succ_mul, Nat.add_assoc, ← Nat.mul_two]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _) twice
  · refine ⟨⟨r, 0, k⟩, rfl, ?_, ?_, ?_⟩
    · change 1 * 2 ^ k ≤ f.capacity
      rw [Nat.one_mul]
      exact fits
    · exact Nat.le_trans start (Nat.le_add_right _ _)
    · change r * f.capacity + 1 * 2 ^ k ≤ y.slots f
      rw [Nat.one_mul]
      rw [Nat.succ_mul] at endAt
      exact Nat.le_trans (Nat.add_le_add_left fits _) endAt

theorem law : Law := by
  refine ⟨split, ?_⟩
  intro f x k positive ok fits
  obtain ⟨same, width⟩ := split f (target f x k)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) ok.2)
  have available : Room f x k ((after f x k).slots f) := by
    rw [after, same]
    exact room ok _
  have larger := increases fits available
  have proper : (after f x k).proper f := ⟨Nat.lt_trans ok.1 larger, width⟩
  have count : x.count ≤ (after f x k).count :=
    (columns ok _).mpr (Nat.le_trans (Nat.le_of_lt larger)
      ((columns proper _).mp (Nat.le_refl _)))
  have header := Nat.add_le_add_left (Nat.mul_le_mul_right f.header count) 1
  exact ⟨proper, same, count, larger,
    Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_of_le_of_lt header larger) positive,
    space fits available⟩

end MVCC.FileGrowth
