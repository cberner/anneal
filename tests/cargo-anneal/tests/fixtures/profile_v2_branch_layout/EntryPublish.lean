-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryRoot
import EntryRootLoops
import TreeCount

namespace Direct.Publish
open Spec TreeFlow PageLog PlanDelete TreeFlow.RemovePath TreeEdit

private theorem select (byte : Bool) (j : Job) (old : Dispatch.Data)
    (small : j.a.choice = Disposition.merge) :
    let a := j.a
    Rebuild byte (present (header a.q 999 a.kept))
      (leaf byte a j.sel) 0
      (Finish.initial a.c old (pendingLeaf a.page j.sel) a.kept)
      (read byte a) := by
  have fit : j.a.ids.length ≤ j.a.n := by
    apply Nat.le_of_not_lt
    intro lt
    have zero : j.a.kept = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)
    unfold Cut.choice at small
    rw [zero] at small
    contradiction
  have selector : ∃ v x, j.sel = Dispatch.Data.tagged v [x] := by
    unfold Job.sel
    cases j.single with
    | false => exact ⟨_, _, rfl⟩
    | true =>
      cases j.a.ids with
      | nil => exact ⟨_, _, rfl⟩
      | cons i rest => cases rest <;> exact ⟨_, _, rfl⟩
  obtain ⟨v, x, sel⟩ := selector
  dsimp only
  rw [sel]
  exact retained _ _ _ _ _ fit

-- Read the original leaf count from the input tree. On a leaf merge,
-- the retained count therefore equals the caller's decremented length.
theorem writeFor (byte : Bool) {c : Config} {d s h v p e m r root ts}
    (base : Starts c d s h v) (atRoot : p = v.root)
    (sound : Sound c d s m p e r)
    (grant : Install c e r root ts) :
    Writes byte c (v.rows.length - m) r root := by
  cases grant with
  | empty => exact empty _ _ _
  | tree q => exact keep _ _ _ _
  | child x => exact promote _ _ _ _
  | branch b g _ => exact rebuilt _ _ _ _ _
  | leaf j buf space =>
    obtain ⟨cfg, src, _, op, merge, kept⟩ := sound
    subst c
    have loc := op.whereAt
    rw [src, atRoot] at loc
    rw [(base.image.ofLeaf loc).2]
    rw [← kept]
    intro old
    exact select byte j old merge

theorem write {c : Config} {d s h v p e m r root ts}
    (base : Starts c d s h v) (atRoot : p = v.root)
    (sound : Sound c d s m p e r)
    (grant : Install c e r root ts) :
    Writes c.keyWidth.isNone c (v.rows.length - m) r root :=
  writeFor _ base atRoot sound grant

end Direct.Publish
