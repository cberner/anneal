-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryNearStart
import InnerMerge
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

variable {a : Leaves} {out : Data} {es : List Event}
  {b : Bool} {stop : Resume.Next}

theorem deliverRows (b : Bool) (ok : a.p.Adjacent)
    (safe : a.cut.kept + a.n < 2 ^ 64) :
    Delivers b a.m (mix b a) := by
  intro out es rest
  have add := Nat.not_le_of_lt safe
  unfold mix
  dsimp only
  cases Nat.lt_or_gt_of_ne (TreeFlow.Repair.distinct ok) with
  | inl lo =>
    have right := Nat.not_lt_of_ge (Nat.le_of_lt lo)
    rw [ite_eq_left lo]
    cases b <;> refine .cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals
      refine .call rfl (.check rfl add (.call rfl (.call rfl (.call rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143, 154, 168, 236,
          260] ?_)))))
      change Run _ _ 134 (Dispatch.pack (state a.m (a.p.neighbor + 1) ++
        [(260, leafBuilder)])) _
      refine .yes rfl lo (.call rfl (.jump rfl (.call rfl (.no rfl right (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143, 154, 168, 236,
          260] ?_))))))
      exact rest
  | inr hi =>
    have left := Nat.not_lt_of_ge (Nat.le_of_lt hi)
    rw [ite_eq_right left]
    cases b <;> refine .cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals
      refine .call rfl (.check rfl add (.call rfl (.call rfl (.call rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143, 154, 168, 236,
          260] ?_)))))
      change Run _ _ 134 (Dispatch.pack (state a.m (a.p.neighbor + 1) ++
        [(260, leafBuilder)])) _
      refine .no rfl left (.jump rfl (.call rfl (.yes rfl hi (.call rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143, 154, 168, 236,
          260] ?_))))))
      exact rest

theorem combined (b : Bool) (ok : a.p.Adjacent) (many : 1 < a.cut.n)
    (len : a.ids.length ≤ a.cut.n) (small : ¬a.large)
    (safe : a.cut.kept + a.n < 2 ^ 64) (xs ys : List Entry) (x : Joined)
    (choice : Choose (Rebuild.divide a.c (together a xs ys)) x)
    {u e ts} (f : Finalize a.c e (a.p.rebuilt x) u ts) :
    Combined b a xs ys x u := by
  have tail := send ok (deliverRows b ok safe) _ x choice u.arg
  refine ⟨finished b f, ?_⟩
  unfold Sweep
  rw [List.append_assoc, List.append_assoc]
  apply startNear ok many len
  cases b <;> refine .no rfl small (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143, 154, 168, 236]
      ?_))))
  all_goals exact tail

end Direct.Repair
