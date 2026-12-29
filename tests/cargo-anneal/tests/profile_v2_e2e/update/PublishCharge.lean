-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishRows
import PublishTrail
import Init.Data.List.Lemmas

namespace Update.Publish.Trail
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath PageLog
open PlanDelete Direct.Repair

-- Only conditional_free retires one of the two old pages. Scanning
-- and rebuilding the unaffected suffix contributes no retirement.
private theorem followingFree (w : Parent) (i : Nat) :
    (following w i).filterMap retired = [] := by
  unfold following
  split <;> rfl

private theorem spanFree (w : Parent) (i n : Nat) :
    (span w i n).filterMap retired = [] := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h : (unchanged w i).filterMap retired = [] := by
      exact followingFree w i
    rw [span, List.filterMap_append, h, ih]
    rfl

theorem lastFree (b : Bool) (m : Merge) (out : Data) :
    (Direct.Repair.last b m out).filterMap retired =
      releases (replaced m.p) := by
  unfold Direct.Repair.last
  rw [List.filterMap_append, followingFree, List.filterMap_append, spanFree]
  cases m with
  | mk p page job => cases job <;> cases b <;> rfl

theorem given (b : Bool) (m : Merge) (need : Prop) (z : Joined) :
    (deliver b m need z)[1]?.bind destinations = some z := by
  cases m with
  | mk p page job => cases job <;> cases z <;> rfl

theorem awardBranch (b : Parts) (gs : Direct.Cuts.Buffers) :
    (do
      let (allocated, _) ← buffers gs (gs.branch b).1
      some (allocated.branch b).2) = some (gs.branch b).2 := by
  cases gs <;> rfl

theorem awardLeaf (xs : List Entry) (k : Bytes) (gs : Direct.Cuts.Buffers) :
    (do
      let (allocated, sep) ← buffers gs (gs.leaf xs k).1
      some (allocated.leaf xs sep).2) = some (gs.leaf xs k).2 := by
  cases gs <;> rfl

-- The page of a built parent comes from event 159. Returning a lone
-- child or an underfull group contributes no parent write.
theorem closing {b c d a} {f : Direct.Cuts.Size} (grant : f.Allowed c d a)
    (path : Finished b c a (f.finish a).1) :
    let last := lastCall f
    Frame.Executes (ending b c a last) (success (f.finish a).1.arg) ∧
      final a last (ending b c a last).start.inputs = some (f.finish a).2 ∧
      Update.Publish.finish a last = some ((f.finish a).1.arg, (f.finish a).2) := by
  cases f with
  | child x =>
    have only : a.nodes = [x] := grant
    refine ⟨?_, rfl, ?_⟩
    · change Frame.Executes (ending b c a .promote) _
      unfold ending
      rw [only]
      obtain ⟨as, inputs, ran⟩ := Frame.run path
      exact ⟨as, inputs, (ran _).mpr rfl⟩
    · rw [lastCall, Update.Publish.finish, only]
      rfl
  | short =>
    obtain ⟨as, inputs, ran⟩ := Frame.run path
    exact ⟨⟨as, inputs, (ran _).mpr rfl⟩, rfl, rfl⟩
  | full g =>
    obtain ⟨as, inputs, ran⟩ := Frame.run path
    exact ⟨⟨as, inputs, (ran _).mpr rfl⟩, rfl, rfl⟩

theorem redirectPaid {w p q own} (g : Rebuild.Grant) (b : Bool) :
    let a := patch w p q g
    let plan := replace b a own
    writes w p (.replace own g) (subtree q) (Returned plan (a.answer own)) =
      some (updates a own g.buf) := by
  let a := patch w p q g
  let plan := replace b a own
  change (do
    let rs ← redirected a own g.buf plan.sub.start.inputs
    some (rs ++ ((if a.copied own then [close a.a.c a.a.p] else []).filterMap
      retired))) = some (updates a own g.buf)
  unfold updates redirected Redirect.requests Redirect.copied
  dsimp only [plan, replace]
  cases h : a.same <;> cases own <;> rfl

-- Distinct successful traces at the same inputs cannot produce
-- different repair results, retirement orders or requests.
theorem deterministic {b w p op v x y xs ys}
    (first : Charged b w p op v x xs) (second : Charged b w p op v y ys) :
    x = y ∧ xs = ys := by
  obtain ⟨i, plan, t, input, prepared, ran, paid⟩ := first
  obtain ⟨i', plan', t', input', prepared', ran', paid'⟩ := second
  cases Option.some.inj (input.symm.trans input')
  cases Option.some.inj (prepared.symm.trans prepared')
  obtain ⟨rfl, same⟩ := unique ran ran'
  exact ⟨same, Option.some.inj (paid.symm.trans paid')⟩

end Update.Publish.Trail
