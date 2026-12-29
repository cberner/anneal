-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryDispose
import EntryFinalize

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete

-- Re-read the left count, then guard exactly one output page.
-- Only the other page still needs a drop at the common return.
theorem both (prior : Data) (b : Bool) (a : Source) (x : Slot) (p q : Page) (k l r : Bytes) :
    Double prior b a x p q k l r := by
  refine ⟨(disposed prior b a x p q k).2, ?_⟩
  unfold guarded
  dsimp only
  cases b <;> refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .call rfl (.call rfl
      (.trim [5, 19, 479, 480, 481, 491, 497, 536, 538, 546, 904, 905] ?_)))))))
  all_goals change Run _ _ 268 (Dispatch.pack
    [(5, .bytes a.v), (19, .word x.i), (479, writable p),
     (480, .bytes k), (481, writable q), (491, .bytes k),
     (497, (withPrior prior x p none).saved), (536, num p), (538, num q),
     (546, .word (LeafEdit.count l)), (904, boolean true), (905, boolean true)]) _
  all_goals
    by_cases left : x.i < LeafEdit.count l
    · rw [ite_eq_left left]
      exact .yes rfl left (.call rfl (.call rfl (.call rfl (.call rfl
        (.call rfl (
          .jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (
          .call (Repair.lateCall 198 rfl) (.jump rfl (.jump rfl (.jump rfl (
          .jump rfl (.jump rfl (.done rfl rfl)))))))))))))))))
    rw [ite_eq_right left]
    exact .no rfl left (.call rfl (.call rfl (.call rfl (.call rfl
      (.check rfl left (
        .call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (
        .jump rfl (.jump rfl (.jump rfl (.call (Repair.lateCall 199 rfl)
        (.jump rfl (
        .jump rfl (.jump rfl (.done rfl rfl))))))))))))))))))

end Direct.AtLeaf
