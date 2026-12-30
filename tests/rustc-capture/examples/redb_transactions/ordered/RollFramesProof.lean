-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RollLoop

namespace MVCC.RollFrames
open TypedCalls MirEvidenceFinishMir

theorem available (pages : List Nat) :
    ∃ t, Bound pages t ∧ t.events = calls pages := by
  obtain ⟨t, ran, observed⟩ := loop pages (enter (path pages))
  exact ⟨t, (TypedSteps.iffUses _ _ t).mp ((TypedSteps.count _ _ 5).trans ran), observed⟩

theorem select (pages : List Nat) :
    (turns pages).filter relevant = pages.map (fun _ => free) := by
  induction pages with
  | nil => rfl
  | cons _ _ ih =>
    rw [turns, List.filter_append, ih]
    rfl

theorem applyAll (pages out : List Nat) :
    MirView.fold release (pages, out) (pages.map (fun _ => free)) =
      some ([], pages.reverse ++ out) := by
  induction pages generalizing out with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact ih (p :: out)

theorem seen {pages t} (ok : Bound pages t) : Seen pages t := by
  obtain ⟨u, pathOk, log⟩ := available pages
  have eq := (TypedSteps.law body_rollPages).2 (path pages)
  cases eq.2 _ _ ok pathOk
  have frees : t.events.filter relevant = pages.map (fun _ => free) := by
    rw [log, calls, List.filter_append, select]
    rfl
  refine ⟨log, frees, effect (fun _ => rfl) ?_⟩
  rw [frees, applyAll, List.append_nil]

theorem law : Law := by
  intro pages
  obtain ⟨t, ok, _⟩ := available pages
  exact ⟨⟨t, ok⟩, fun _ => seen⟩

end MVCC.RollFrames
