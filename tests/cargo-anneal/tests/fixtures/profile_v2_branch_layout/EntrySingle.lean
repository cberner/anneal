-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySend
import EntryInnerSpec
import InnerMerge
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

variable {a : Pair} {x : Child} {v : Parts} {out : Data} {es : List Event}
  {b : Bool} {stop : Resume.Next}

theorem deliverOne (b : Bool) (ok : a.p.Adjacent)
    (safe : a.count + 1 < 2 ^ 64) :
    Delivers b (a.start x) (singleton b a x) := by
  intro out es rest
  have add := Nat.not_le_of_lt safe
  unfold singleton push
  dsimp only
  cases Nat.lt_or_gt_of_ne (TreeFlow.Repair.distinct ok) with
  | inl lo =>
    have right := Nat.not_lt_of_ge (Nat.le_of_lt lo)
    rw [ite_eq_left lo]
    cases b <;> refine .cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals
      refine .call rfl (.check rfl add (.call rfl (.call rfl (.jump rfl
        (.call rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389, 394, 408, 423, 447, 457]
          ?_)))))))
      change Run _ _ 235 (Dispatch.pack (state (a.start x) (a.p.neighbor + 1) ++
        [(447, nested), (457, .bytes a.link)])) _
      refine .yes rfl lo (.call rfl (.call rfl (.jump rfl
        (.call rfl (.no rfl right (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389, 394, 408, 423, 447]
          ?_)))))))
      exact rest
  | inr hi =>
    have left := Nat.not_lt_of_ge (Nat.le_of_lt hi)
    rw [ite_eq_right left]
    cases b <;> refine .cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals
      refine .call rfl (.check rfl add (.call rfl (.call rfl (.jump rfl
        (.call rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389, 394, 408, 423, 447, 457]
          ?_)))))))
      change Run _ _ 235 (Dispatch.pack (state (a.start x) (a.p.neighbor + 1) ++
        [(447, nested), (457, .bytes a.link)])) _
      refine .no rfl left (.jump rfl (.call rfl
        (.yes rfl hi (.call rfl (.call rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389, 394, 408, 423, 447]
          ?_)))))))
      exact rest

end Direct.Repair
