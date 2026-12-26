-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillRepair

namespace FillBounds
open Spec TreeFlow BuilderBudget PageLog Window

-- Use the neighbor's count and total length as read from the live
-- store. Never require a neighbor outside the parent's actual slots.
private theorem observe (w : Work) (i : Nat) (src : Sources w)
    (ne : w.rows ≠ []) (small : leafSize w.c w.rows < Nat.div w.c.pageSize 3) :
    (w.observe i).2 =
      if i < w.p.n ∧ absorbs w.c w.rows (w.old i) = true then w.extend i
      else w.initial := by
  unfold Work.observe
  by_cases bound : i < w.p.n
  · rw [ite_eq_left bound]
    let ⟨_, count, bytes⟩ := src i bound
    rw [count, bytes]
    by_cases big : (w.old i).length = 1 ∧ w.c.pageSize ≤ leafSize w.c (w.old i)
    · rw [ite_eq_left big, ite_eq_right (fun h =>
        ((wants _ _ _).mp h.2).2.2 big)]
    · rw [ite_eq_right big, ite_eq_left
        (And.intro bound ((wants _ _ _).mpr ⟨ne, small, big⟩))]
  rw [ite_eq_right bound, ite_eq_right (fun h => bound h.1)]

theorem windows (law : Window.Law) (range : Packing.GreedyLaw) : Windows := by
  intro w d s input i
  let ⟨src, _, data, ready⟩ := law w d s input
  let ⟨_, _, _, fields, _⟩ := data
  refine ⟨?_, leaves_bound _ _, (range _ _ fields).1, ?_⟩
  · unfold Work.selected Work.choose
    by_cases ne : 0 < w.rows.length
    · rw [ite_eq_left ne]
      by_cases low : leafSize w.c w.rows < Nat.div w.c.pageSize 3
      · rw [ite_eq_left low]
        exact observe w i src (List.length_pos_iff.mp ne) low
      rw [ite_eq_right low, ite_eq_right (fun h => low ((wants _ _ _).mp h.2).2.1)]
    rw [ite_eq_right ne, ite_eq_right (fun h => ne
      (List.length_pos_iff.mpr ((wants _ _ _).mp h.2).1))]
  intro grants
  let ⟨leaves, _, _, counts, outcomes⟩ := ready grants
  exact ⟨leaves, counts, outcomes⟩

end FillBounds
