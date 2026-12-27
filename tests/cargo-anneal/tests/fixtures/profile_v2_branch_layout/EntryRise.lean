-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryRiseSpec
import EntryFinalize

namespace Direct.Rise
open Spec Dispatch TreeFlow TreeFlow.Grow PlanDelete

variable {l : Lift.Layer} {r : Result}

theorem unchanged (b : Bool) (empty : r.sibling = none) :
    same b l r := by
  cases r with
  | mk left sib inserted old =>
    cases empty
    cases b <;> refine .call rfl (.jump rfl
    (.cut ?_))
    all_goals refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (.call
      (Repair.lateCall 225 rfl)
      (.done rfl rfl)))))

theorem inplace (b : Bool) (empty : r.sibling = none) :
    installed b l r := by
  cases r with
  | mk left sib inserted old =>
    cases empty
    cases b <;> refine .call rfl (.call rfl (.jump rfl (.call rfl (.call rfl (
        .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
        .call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
        (.cut ?_)))))))))))))))
    all_goals refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals exact .jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl))))

theorem duplicate (b : Bool) (g : Rebuild.Grant) (empty : r.sibling = none)
    (size : g.buf.length = l.a.page.length) : copied b l r g := by
  have bounds : 0 ≤ g.buf.length ∧ g.buf.length ≤ g.buf.length ∧
      l.a.page.length = g.buf.length - 0 :=
    ⟨Nat.zero_le _, Nat.le_refl _, size.symm⟩
  cases r with
  | mk left sib inserted old =>
    cases empty
    cases b <;> refine .call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (
        .jump rfl (.call rfl (.call rfl (.jump rfl
        (.cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩)))))))))
    all_goals refine .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
        .call rfl (.copy rfl bounds (.trim [1, 2, 594, 603, 691, 693] ?_)))))))
    all_goals change Dispatch.Path _ _ _ 355 (Dispatch.pack
      [(1, helper l.c), (2, l.a.old), (594, .word l.i),
       (603, (Result.mk left none inserted old).arg), (691, num l.p),
       (693, writable g.p)]) _
    all_goals refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
        .call rfl (.call rfl (.jump rfl (.cut ?_))))))))
    all_goals refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals exact .jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl))))

end Direct.Rise
