-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutMathClient
import ClaimGridProof
import GrowMathProof

namespace MVCC.LayoutMath
open FileGrowth GrowMath

variable {f : Format} {x : Layout}

theorem regionCount (ok : x.proper f) : 0 < x.count := by
  apply Nat.lt_of_not_ge
  intro zero
  have le := (columns ok _).mp zero
  rw [Nat.zero_mul] at le
  exact Nat.not_le_of_lt ok.1 le

theorem last (ok : x.proper f) :
    index x * f.capacity + width f x = x.slots f := by
  have back : (index x).succ = x.count := Nat.sub_add_cancel (regionCount ok)
  unfold width
  split
  · rename_i zero
    rw [← Nat.succ_mul, back, Layout.count, ite_eq_left zero, Layout.slots, zero, Nat.add_zero]
  · rename_i ne
    have eq : index x = x.full := by
      rw [index, Layout.count, ite_eq_right ne]
      rfl
    rw [eq]
    rfl

theorem length (ok : x.proper f) :
    base f (index x) + row f (width f x) = x.len f := by
  have back : index x + 1 = x.count := Nat.sub_add_cancel (regionCount ok)
  rw [base, row, ← Nat.add_mul, row, ClaimGrid.endAt, back, last ok]
  rfl

theorem checked (ok : Input f x) : Checked f x := by
  have cap := Nat.lt_of_le_of_lt (Nat.zero_le _) ok.proper.2
  have count := regionCount ok.proper
  have lastIndex : index x < x.count := Nat.sub_lt count (by decide)
  have eq : x.full * region f + portion f x = current f x := by
    rw [region, ← Nat.mul_assoc, portion, ← Nat.add_mul]
    rfl
  have lower : x.full * region f ≤ current f x := eq ▸ Nat.le_add_right _ _
  have upper : current f x < (x.full + 1) * region f := by
    rw [Nat.succ_mul, ← eq]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ok.proper.2 ok.positive) _
  have div : quotient f x = x.full := Nat.div_eq_of_lt_le lower upper
  refine ⟨ok, cap, count, lastIndex, ⟨?_, ?_⟩, ?_, eq, ?_, ⟨Nat.mul_pos cap ok.positive, ?_⟩,
    ⟨div, ?_⟩, lower, upper, length ok.proper⟩
  · intro zero
    have full : x.count = x.full := by rw [Layout.count, ite_eq_left zero]
    exact Nat.lt_of_lt_of_eq lastIndex full
  · intro tail
    rw [index, Layout.count, ite_eq_right (Nat.ne_of_gt tail)]
    rfl
  · unfold width
    split
    · exact ⟨cap, Nat.le_refl _⟩
    · exact ⟨Nat.pos_of_ne_zero (by assumption), Nat.le_of_lt ok.proper.2⟩
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) ok.file
  · exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ok.stride
  · rw [remainder, div, ← eq, Nat.add_sub_cancel_left]

theorem law : Law := by
  refine ⟨fun _ _ => checked, ?_⟩
  intro f x k ok stride
  have up := (GrowMath.law _ _ _ ok.math).expanded
  exact ⟨⟨ok.math.positive, ok.size, ok.capacity, ok.header, stride, ok.math.proper,
    Nat.le_trans up.count ok.regions, Nat.lt_trans up.length ok.math.file⟩,
    ok.math.positive, ok.size, ok.capacity, ok.header, stride, up.proper, ok.regions,
    ok.math.file⟩

end MVCC.LayoutMath
