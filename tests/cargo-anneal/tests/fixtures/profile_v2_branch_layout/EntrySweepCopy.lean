-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySweepStart
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

variable {m : Merge} {es : List Event} {i : Nat} {b : Bool}
  {post : Data → Prop} {stop : Resume.Next}

theorem untouched (more : i < m.p.n) (other : i ≠ m.p.i)
    (away : i ≠ m.p.neighbor) (rest : loop b m post stop (i + 1) es) :
    loop b m post stop i (unchanged m.p i ++ es) := by
  have sub := Nat.not_lt_of_ge (Nat.lt_of_le_of_lt (Nat.zero_le _) more)
  unfold unchanged following
  by_cases withKey : i < m.p.n - 1
  · rw [ite_eq_left withKey]
    cases m with
    | mk p data job =>
      cases job with
      | leaf bs tag arg removed =>
        cases b <;> refine .more rfl more (.jump rfl (.no rfl other
          (.call rfl (.jump rfl (.call rfl (.jump rfl (.no rfl away
          (.call rfl (.call rfl (.check rfl sub (.yes rfl withKey
          (.trim [1, 2, 3, 4, 5, 32, 36,
            123, 124, 125, 137, 143, 154, 168, 236, 243] ?_))))))))))))
        all_goals
          change Dispatch.Path _ post stop 181 (Dispatch.pack
            (state ⟨p, data, .leaf bs tag arg removed⟩ (i + 1) ++
              [(243, .word i)])) _
          refine .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
            (.jump rfl (.trim [1, 2, 3, 4, 5, 32, 36,
              123, 124, 125, 137, 143, 154, 168, 236] ?_))))))
          exact rest
      | child x n =>
        cases b <;> refine .more rfl more (.jump rfl (.no rfl other
          (.call rfl (.jump rfl (.call rfl (.jump rfl (.no rfl away
          (.call rfl (.call rfl (.check rfl sub (.yes rfl withKey
          (.trim [1, 2, 3, 4, 5, 32, 36,
            387, 388, 389, 394, 408, 423, 430] ?_))))))))))))
        all_goals
          change Dispatch.Path _ post stop 284 (Dispatch.pack
            (state ⟨p, data, .child x n⟩ (i + 1) ++
              [(430, .word i)])) _
          refine .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
            (.jump rfl (.trim [1, 2, 3, 4, 5, 32, 36,
              387, 388, 389, 394, 408, 423] ?_))))))
          exact rest
      | group a n =>
        cases b <;> refine .more rfl more (.jump rfl (.no rfl other
          (.call rfl (.jump rfl (.call rfl (.jump rfl (.no rfl away
          (.call rfl (.call rfl (.check rfl sub (.yes rfl withKey
          (.trim [1, 2, 3, 4, 5, 32, 36,
            577, 578, 579, 584, 598, 613, 620] ?_))))))))))))
        all_goals
          change Dispatch.Path _ post stop 408 (Dispatch.pack
            (state ⟨p, data, .group a n⟩ (i + 1) ++
              [(620, .word i)])) _
          refine .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
            (.jump rfl (.trim [1, 2, 3, 4, 5, 32, 36,
              577, 578, 579, 584, 598, 613] ?_))))))
          exact rest
  rw [ite_eq_right withKey]
  cases m with
  | mk p data job =>
    cases job with
    | leaf bs tag arg removed =>
      cases b <;> refine .more rfl more (.jump rfl (.no rfl other
        (.call rfl (.jump rfl (.call rfl (.jump rfl (.no rfl away
        (.call rfl (.call rfl (.check rfl sub
        (.no rfl withKey (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36,
          123, 124, 125, 137, 143, 154, 168, 236] ?_)))))))))))))))
      all_goals exact rest
    | child x n =>
      cases b <;> refine .more rfl more (.jump rfl (.no rfl other
        (.call rfl (.jump rfl (.call rfl (.jump rfl (.no rfl away
        (.call rfl (.call rfl (.check rfl sub
        (.no rfl withKey (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389, 394, 408, 423] ?_)))))))))))))))
      all_goals exact rest
    | group a n =>
      cases b <;> refine .more rfl more (.jump rfl (.no rfl other
        (.call rfl (.jump rfl (.call rfl (.jump rfl (.no rfl away
        (.call rfl (.call rfl (.check rfl sub
        (.no rfl withKey (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613] ?_)))))))))))))))
      all_goals exact rest

theorem endVisit (more : m.p.neighbor < m.p.n)
    (rest : loop b m post stop (m.p.neighbor + 1) es) :
    visit b m post stop (after m) (following m.p m.p.high ++ es) := by
  have sub := Nat.not_lt_of_ge (Nat.lt_of_le_of_lt (Nat.zero_le _) more)
  unfold following
  by_cases withKey : m.p.high < m.p.n - 1
  · rw [ite_eq_left withKey]
    cases m with
    | mk p data job =>
      cases job with
      | leaf bs tag arg removed =>
        cases b <;> refine .jump rfl (.call rfl (.check rfl sub
          (.yes rfl withKey (.call rfl (.jump rfl (.call rfl
          (.jump rfl (.jump rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 32, 36,
            123, 124, 125, 137, 143, 154, 168, 236] ?_))))))))))
        all_goals exact rest
      | child x n =>
        cases b <;> refine .jump rfl (.call rfl (.check rfl sub
          (.yes rfl withKey (.call rfl (.jump rfl (.call rfl
          (.jump rfl (.jump rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389, 394, 408, 423] ?_))))))))))
        all_goals exact rest
      | group a n =>
        cases b <;> refine .jump rfl (.call rfl (.check rfl sub
          (.yes rfl withKey (.call rfl (.jump rfl (.call rfl
          (.jump rfl (.jump rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613] ?_))))))))))
        all_goals exact rest
  rw [ite_eq_right withKey]
  cases m with
  | mk p data job =>
    cases job with
    | leaf bs tag arg removed =>
      cases b <;> refine .jump rfl (.call rfl (.check rfl sub
        (.no rfl withKey (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36,
          123, 124, 125, 137, 143, 154, 168, 236] ?_)))))))
      all_goals exact rest
    | child x n =>
      cases b <;> refine .jump rfl (.call rfl (.check rfl sub
        (.no rfl withKey (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389, 394, 408, 423] ?_)))))))
      all_goals exact rest
    | group a n =>
      cases b <;> refine .jump rfl (.call rfl (.check rfl sub
        (.no rfl withKey (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613] ?_)))))))
      all_goals exact rest

end Direct.Repair
