-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutHeld

namespace MutCursor
open Spec
open Scan (Data ok absent)

variable {a : Profile} {i : Image} {s : State} {l r : List Entry}

-- Once no run remains, settling a delayed removal either recovers the
-- exact path at this gap or reports the failed fetch.
theorem Ready.locate (ready : Ready a i s l r) (idle : s.run = absent)
    (z : Storage a) :
    (∃ pos log, Settled z i l r s (clean i.root pos) log ∧
      Valid a i ∧ At a i pos l r) ∨
    ∃ log, Unsettled z i s log := by
  cases ready.settle z with
  | inr fail => exact .inr fail
  | inl done =>
    obtain ⟨t, log, settled, next, clear⟩ := done
    have empty : t.run = absent := by
      cases settled
      · exact idle
      · rfl
    cases next with
    | resting valid path => exact .inl ⟨_, _, settled, valid, path⟩
    | postponed => cases clear
    | waiting => cases empty

private theorem still {allow d pos out next u v log}
    (seen : Seen a i allow false d pos l r out next u v log) : u = l ∧ v = r := by
  cases seen <;> exact ⟨rfl, rfl⟩

-- The state invariant decides whether the run is present. No
-- equality test on the arbitrary data in the rest of the cursor.
private theorem has_run (ready : Ready a i s l r) :
    s.run = absent ∨ s.run ≠ absent := by
  cases ready with
  | resting | postponed => exact .inl rfl
  | waiting => exact .inr fun eq => (by cases eq)

theorem peeking : Peeking := by
  intro a i s l r ready d z
  rcases has_run ready with idle | busy
  · cases ready.locate idle z with
    | inr fail =>
      obtain ⟨_, fail⟩ := fail
      exact .inr ⟨_, _, _, _, .settle fail,
        (inspection d _ _ _).2 _ (settle_failure false d fail.ran)⟩
    | inl done =>
      obtain ⟨_, _, settled, valid, path⟩ := done
      cases observe (moving := false) (d := d) (allow := z.access.allow)
          (e := z.access.error) valid path with
      | inl read =>
        obtain ⟨_, _, _, _, _, seen, next, _⟩ := read
        obtain ⟨rfl, rfl⟩ := still seen
        exact .inl ⟨_, _, _, .idle settled seen, seen.gives, .resting valid next,
          (inspection d _ _ _).1 _ (seen.inner settled.ran)⟩
      | inr fail =>
        obtain ⟨_, _, visit, _⟩ := fail
        exact .inr ⟨_, _, _, _, .visit settled visit,
          (inspection d _ _ _).2 _ (visit_failure false visit settled.ran)⟩
  cases ready with
  | resting | postponed => exact False.elim (busy rfl)
  | waiting w has =>
    cases w.held has d z with
    | inl read =>
      obtain ⟨_, _, source, gives, run⟩ := read
      exact .inl ⟨_, _, _, .buffered (ends _) source, gives, .waiting w has,
        (inspection d _ _ _).1 _ run⟩
    | inr fail =>
      obtain ⟨_, _, failure, run⟩ := fail
      exact .inr ⟨_, _, _, .buffered, failure, (inspection d _ _ _).2 _ run⟩

end MutCursor
