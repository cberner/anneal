-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RetryLoop

namespace MVCC.RetryFrames
open TypedCalls MirEvidenceBuddyMir

theorem available (low ok misses) :
    ∃ t, Bound low ok misses t ∧ t.events = calls low ok misses := by
  obtain ⟨t, steps, log⟩ := loop low ok misses (enter (path low ok misses))
  exact ⟨t, (TypedSteps.iffUses _ _ t).mp ((TypedSteps.count _ _ 1).trans steps), log⟩

theorem reduce (low order misses last) :
    MirView.fold (step low order) (.find misses last)
        ((calls low last.isSome misses).filter relevant) =
      some (.done (output order last)) := by
  induction misses with
  | nil =>
    cases last with
    | none => rfl
    | some hit =>
      cases hit
      cases low <;> rfl
  | cons i xs ih =>
    rw [calls, List.filter_append]
    cases low <;> exact ih

theorem law : Law := by
  intro low ok misses
  obtain ⟨u, ran, log⟩ := available low ok misses
  refine ⟨⟨u, ran⟩, ?_⟩
  intro t bound last order same
  subst ok
  have eq : t = u := (TypedSteps.law body_retry).2 _ |>.2 _ _ bound ran
  subst t
  have folded : MirView.fold (step low order) (.find misses last)
      (u.events.filter relevant) = some (.done (output order last)) := by
    rw [log]
    exact reduce low order misses last
  exact ⟨log, folded, effect (fun _ => rfl) folded⟩

end MVCC.RetryFrames
