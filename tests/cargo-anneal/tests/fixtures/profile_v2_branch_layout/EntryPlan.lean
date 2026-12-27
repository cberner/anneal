-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPlanSpec

namespace Direct.CutPath
open Spec Dispatch TreeFlow PlanDelete PageLog BuilderBudget

theorem planned (b : Bool) (a : Cut) : Planned b a := by
  unfold Planned Cut.choice disposition
  dsimp only
  cases Nat.eq_zero_or_pos a.kept with
  | inl empty =>
    rw [ite_eq_left empty, ite_eq_left empty]
    cases b <;> exact .call rfl (.yes rfl empty (.jump rfl (.done rfl rfl)))
  | inr pos =>
    have nonzero := Nat.ne_of_gt pos
    rw [ite_eq_right nonzero, ite_eq_right nonzero]
    cases Nat.lt_or_ge (keyStart a.c a.kept + a.bytes) (Nat.div a.c.pageSize 3) with
    | inl merge =>
      rw [ite_eq_left merge]
      cases b <;> exact .call rfl (.no rfl nonzero (.call rfl (.call rfl
        (.call rfl (.call rfl (.yes rfl merge (.jump rfl (.jump rfl
        (.done rfl rfl)))))))))
    | inr rebuild =>
      have keep := Nat.not_lt_of_ge rebuild
      rw [ite_eq_right keep]
      cases b <;> exact .call rfl (.no rfl nonzero (.call rfl (.call rfl
        (.call rfl (.call rfl (.no rfl keep (.jump rfl (.jump rfl
        (.done rfl rfl)))))))))

theorem built (b : Bool) (a : Cut) : Built b a := by
  cases b <;> refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  all_goals
    exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (
      .jump rfl (.done rfl rfl)))))))))))

theorem linked (b : Bool) :
    Linked b (if b then ByteProgram.program else WordProgram.program) := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Direct.CutPath
