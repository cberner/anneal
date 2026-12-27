-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryAtSpec

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete

variable {a : Source} {x : Slot}

theorem closure (b : Bool) (a : Source) (x : Slot) : Closure b a x := by
  cases x with
  | mk i found right own =>
    cases found <;> cases b <;> exact .jump rfl (.call rfl (.call rfl
      (.call rfl (.jump rfl (.done rfl rfl)))))

theorem fast (b : Bool) (yes : x.CanEdit a) : Allowed b a x 54 := by
  refine ⟨fun _ => closure b a x, ?_⟩
  cases x with
  | mk i found right own =>
    obtain ⟨rfl, fits⟩ := yes
    cases b <;> exact .call rfl (.call rfl (.jump rfl (.call rfl
      (.yes rfl fits (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))))

theorem slow (b : Bool) (no : ¬x.CanEdit a) : Allowed b a x 89 := by
  refine ⟨fun _ => closure b a x, ?_⟩
  cases x with
  | mk i found right own =>
    cases own with
    | false =>
      cases b <;> exact .call rfl (.call rfl (.jump rfl (.jump rfl
        (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))
    | true =>
      have denied : ¬(Slot.mk i found right true).Permission a :=
        fun h => no ⟨rfl, h⟩
      cases b <;> exact .call rfl (.call rfl (.jump rfl (.call rfl
        (.no rfl denied (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))))

end Direct.AtLeaf
