-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryBatchSpec

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete

-- Both builder outcomes consume the old page in the same order.
-- Keep the two drop flags and the promoted key for the split return.
theorem disposed (prior : Data) (b : Bool) (a : Source) (x : Slot) (p q : Page) (k : Bytes) :
    let body := Path.insert b
    release prior b a x (Saved body 226 0 (wholeEnd prior a x p)) 208
      (Dispatch.pack (onePage a x p)) ∧
    release prior b a x (Saved body 261 0 (splitEnd prior a x p q k)) 243
      (Dispatch.pack (twoPages a x p q k)) := by
  cases x with
  | mk i found right own =>
    cases found with
    | false =>
      cases b <;> constructor
      all_goals exact .jump rfl (.call rfl (.call rfl (.jump rfl
        (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))
    | true =>
      cases own with
      | false =>
        cases b <;> constructor
        all_goals refine .jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
        (.cut ?_)))))
        all_goals refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
        all_goals exact .call rfl (.jump rfl (.jump rfl
          (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))
      | true =>
        cases b <;> constructor
        all_goals refine .jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (
            .call rfl (.call rfl (.cut ?_)))))))
        all_goals refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
        all_goals exact .call rfl (.call rfl (.jump rfl (.jump rfl
          (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))

theorem single (prior : Data) (b : Bool) (a : Source) (x : Slot) (p : Page) (page : Bytes) :
    Single prior b a x p page := by
  refine ⟨(disposed prior b a x p p []).1, ?_⟩
  cases b <;> exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (
      .jump rfl (.jump rfl (.done rfl rfl))))))))))))

end Direct.AtLeaf
