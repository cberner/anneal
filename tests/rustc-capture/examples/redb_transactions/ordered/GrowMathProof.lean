-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowMathClient
import FileGrowthProof

namespace MVCC.GrowMath
open FileGrowth

variable {f : Format} {x : Layout} {k : Nat}

theorem branch (ok : Input f x k) : Branch f x k (route f x k) := by
  have cmp : 2 * block f k < region f - portion f x ↔
      2 * 2 ^ k < f.capacity - x.tail := by
    rw [block, region, portion, ← Nat.mul_assoc, ← Nat.sub_mul]
    exact ⟨fun lt => Nat.lt_of_not_ge fun ge =>
      Nat.not_le_of_lt lt (Nat.mul_le_mul_right _ ge),
      fun lt => Nat.mul_lt_mul_of_pos_right lt ok.positive⟩
  unfold route
  split
  · assumption
  rename_i full
  have pos := Nat.pos_of_ne_zero full
  split
  · exact ⟨pos, by assumption⟩
  rename_i tail
  split
  · exact ⟨pos, Nat.pos_of_ne_zero tail, cmp.mpr (by assumption)⟩
  · rename_i no
    exact ⟨pos, Nat.pos_of_ne_zero tail, Nat.le_of_not_gt (fun h => no (cmp.mp h))⟩

theorem scale (a b c : Nat) : a * c * b = a * b * c := by
  rw [Nat.mul_assoc, Nat.mul_comm c, ← Nat.mul_assoc]

theorem desired (ok : Input f x k) :
    bytes f x k (route f x k) = target f x k * f.size := by
  have seen := branch ok
  unfold target
  cases eq : route f x k with
  | first =>
    rw [bytes, current, block, demand, scale _ 2, scale _ 2,
      ← Nat.add_mul, Nat.mul_max_mul_right]
  | whole =>
    rw [eq] at seen
    rw [bytes, current, region, demand, Layout.slots, seen.2, Nat.add_zero,
      Nat.succ_mul, Nat.add_mul]
  | fill =>
    rw [bytes, current, region, portion, ← Nat.sub_mul, ← Nat.add_mul,
      demand, Layout.slots, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt ok.proper.2),
      Nat.succ_mul]
  | extra =>
    rw [bytes, current, region, portion, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.sub_mul,
      demand, Layout.slots, Nat.add_right_comm, Nat.add_sub_cancel,
      Nat.add_mul x.full 2 f.capacity]

theorem bounded (ok : Input f x k) : Bounds f x k (route f x k) := by
  have size : block f k ≤ region f := Nat.mul_le_mul_right _ ok.fits
  have tail : portion f x ≤ region f :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt ok.proper.2)
  have double : 2 * region f < word := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ok.limit
  have one : region f ≤ 2 * region f := by rw [Nat.two_mul]; exact Nat.le_add_right _ _
  have twice := Nat.mul_le_mul_left 2 size
  have enough := Nat.lt_of_le_of_lt one double
  have increment := Nat.lt_of_le_of_lt (Nat.add_le_add_left one _) ok.limit
  refine ⟨Nat.lt_of_le_of_lt size enough, enough, Nat.lt_of_le_of_lt twice double,
    tail, ?_, ?_, increment, ?_, double, ok.limit, ?_⟩
  · intro first
    have path := branch ok
    rw [first] at path
    have equal : current f x = portion f x := by
      rw [current, Layout.slots, show x.full = 0 from path,
        Nat.zero_mul, Nat.zero_add, portion]
    rw [equal, Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 tail) double
  · rw [Nat.mul_comm (block _ _) 2]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left twice _) ok.limit
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) _) increment
  · exact Nat.le_trans tail (Nat.le_trans one (Nat.le_add_left _ _))

theorem law : Law := fun f x k ok =>
  ⟨FileGrowth.law.2 f x k ok.positive ok.proper ok.fits, branch ok, desired ok, bounded ok⟩

end MVCC.GrowMath
