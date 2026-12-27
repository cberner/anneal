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

-- End the sibling lease and the old parent lease separately. Each
-- conditional_free must have the number of the page just dropped.
private theorem retired (b : Bool) (m : Merge) (out : Data) :
    Run (repair b) (success out) 426
      (Dispatch.pack [(1, helper m.p.c), (2, m.p.a.old), (4, m.job.input),
        (5, num m.p.parent), (44, out)]) (retire m.p) := by
  cases m with
  | mk p bs job =>
    cases job <;> cases b <;>
      exact .call rfl (.call rfl (.jump rfl (.done rfl rfl)))

theorem endLoop (b : Bool) (m : Merge) (out : Data) :
    loop b m (fun x => x = success out) (fun _ _ => False)
      m.p.n (release b m out) := by
  have stop := Nat.le_refl m.p.n
  cases m with
  | mk p data job =>
    cases job with
    | leaf bs tag arg removed =>
      have done := retired b (Merge.mk p data (.leaf bs tag arg removed)) out
      cases b <;> refine .stop rfl stop
        (.jump rfl (.call rfl (.call rfl (.jump rfl (.jump rfl (
             .jump rfl (.call rfl (.call rfl (.call rfl (.jump rfl (
             .call rfl (.jump rfl (.trim [1, 2, 4, 5, 44] ?_)))))))))))))
      all_goals exact done
    | child x n =>
      have done := retired b (Merge.mk p data (.child x n)) out
      cases b <;> refine .stop rfl stop
        (.jump rfl (.call rfl (.call rfl (.jump rfl (.jump rfl (
             .jump rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.trim [1, 2, 4, 5, 44] ?_)))))))))))
      all_goals exact done
    | group a n =>
      have done := retired b (Merge.mk p data (.group a n)) out
      cases b <;> refine .stop rfl stop
        (.jump rfl (.call rfl (.call rfl (.jump rfl (.jump rfl (
             .jump rfl (.call (lateCall 208 rfl) (.call rfl (.call rfl (.jump rfl (
             .jump rfl (.jump rfl (.trim [1, 2, 4, 5, 44] ?_)))))))))))))
      all_goals exact done

end Direct.Repair
