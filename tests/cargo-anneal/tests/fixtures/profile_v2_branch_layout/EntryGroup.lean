-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySequence
import InnerMerge
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

variable {a : Pair} {x : Child} {v : Parts} {out : Data} {es : List Event}
  {b : Bool} {stop : Resume.Next}

theorem deliverGroup (b : Bool) (ok : a.p.Adjacent)
    (safe : a.count + v.nodes.length < 2 ^ 64) :
    Delivers b (a.partialGroup v) (group b a v) := by
  intro out es rest
  have len : v.children.length = v.nodes.length := List.length_map _
  have add : ¬2 ^ 64 ≤ a.count + v.children.length := by
    rw [len]
    exact Nat.not_le_of_lt safe
  unfold group
  rw [← len]
  unfold push
  dsimp only
  cases Nat.lt_or_gt_of_ne (TreeFlow.Repair.distinct ok) with
  | inl lo =>
    have right := Nat.not_lt_of_ge (Nat.le_of_lt lo)
    rw [ite_eq_left lo]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    cases b <;> refine .cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals
      refine .call rfl (.jump rfl (.check rfl add (.call rfl (.call rfl
        (.jump rfl (.call rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613, 637, 649]
          ?_))))))))
      change Run _ _ 337 (Dispatch.pack (pairArgs a v)) _
      refine .yes rfl lo (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613, 637, 649,
          662] ?_)))
      refine vectorNodes (a := a) (v := v) (early := true) ?_ v.nodes
      refine .call rfl (.jump rfl (.call rfl (.no rfl right (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613, 637] ?_)))))
      exact rest
  | inr hi =>
    have left := Nat.not_lt_of_ge (Nat.le_of_lt hi)
    rw [ite_eq_right left]
    simp only [List.cons_append, List.append_assoc]
    cases b <;> refine .cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals
      refine .call rfl (.jump rfl (.check rfl add (.call rfl (.call rfl
        (.jump rfl (.call rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613, 637, 649]
          ?_))))))))
      change Run _ _ 337 (Dispatch.pack (pairArgs a v)) _
      refine .no rfl left (.jump rfl (.call rfl (.yes rfl hi (.call rfl
        (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613, 637, 649,
          706] ?_)))))))
      exact vectorNodes (early := false) rest v.nodes

end Direct.Repair
