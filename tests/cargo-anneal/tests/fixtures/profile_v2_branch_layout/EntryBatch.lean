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

theorem whole (b : Bool) (a : Source) (x : Slot) (xs : List Entry)
    (p : Page) (fit : ¬Rebuild.divide a.c xs) : Whole b a x xs p := by
  cases b <;> exact .call rfl (.no rfl fit
    (.call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl
    (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))))))

theorem halves (b : Bool) (a : Source) (x : Slot) (xs : List Entry)
    (p q : Page) (k : Bytes) (big : Rebuild.divide a.c xs) :
    Halves b a x xs p q k := by
  cases b <;> refine .call rfl (.yes rfl big
    (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.cut ?_)))))))
  all_goals refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  all_goals exact .call rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)

end Direct.AtLeaf
