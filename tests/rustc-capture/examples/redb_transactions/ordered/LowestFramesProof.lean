-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestTrials
import LowestLoopProof
import LowestExtentProof

namespace MVCC.LowestFrames
open BitmapOps LowestLoop

variable {b c : Grid} {p q : M1.Page}

theorem down (cut : Reservation.Split b p c q) (i v) :
    q.order ≤ p.order ∧
    MirView.fold step (b, p) (halves i v (p.order - q.order)) = some (c, q) := by
  induction cut generalizing v with
  | done =>
    rw [Nat.sub_self]
    exact ⟨Nat.le_refl _, rfl⟩
  | @divide a z j d after last _ ih =>
    obtain ⟨le, reached⟩ := ih (child v)
    refine ⟨Nat.le_succ_of_le le, ?_⟩
    change MirView.fold step _ (halves _ _ (d + 1 - last.order)) = _
    change last.order ≤ d at le
    rw [Nat.succ_sub le]
    exact reached

theorem before (ms n state cursor) :
    ∃ i v, MirView.fold step state (turns cursor ms n) =
      MirView.fold step state (halves i v n) := by
  induction ms generalizing cursor with
  | nil => exact ⟨cursor.index, cursor.block, rfl⟩
  | cons m ms ih =>
    obtain ⟨i, v, eq⟩ := ih (advance cursor m)
    exact ⟨i, v, by cases m <;> exact eq⟩

theorem deliver (ms) (cut : Reservation.Split b p c q) :
    MirView.fold step (b, p) (calls ms (p.order - q.order)) = some (c, q) := by
  obtain ⟨i, v, eq⟩ := before ms (p.order - q.order) (b, p) LowestLoop.initial
  exact eq.trans (down cut i v).2

theorem law : Law := by
  intro r a p best b ts c race cut
  have path := LowestLoop.law (moves ts) (best.order - p.order)
  constructor
  · obtain ⟨caller, ok⟩ := path.1
    obtain ⟨calls, run⟩ := recorded race
    exact ⟨⟨caller, calls⟩, ok, run⟩
  · intro log ok
    have used := path.2 log.main ok.1
    have same := (LowestPlan.splitResult (LowestPlan.ranked race).valid cut).1
    have placed := (LowestPlan.law.2.2 _ _ _ _ _ _ _ race).2 c p.index cut
    refine ⟨used, played ok.2, used.2 _ _ _ _ (deliver _ cut), ?_, placed.2.2, placed.2.1⟩
    intro x
    rw [same]
    exact LowestExtent.best race x

end MVCC.LowestFrames
