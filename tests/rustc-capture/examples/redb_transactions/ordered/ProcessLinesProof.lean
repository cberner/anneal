-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProcessLinesClient
import ClaimFramesProof

namespace MVCC.ProcessLines
open TypedCalls Unpersisted MirEvidenceUnpersistedMir SweepPlan

theorem collected (s : State) (ps) :
    Callbacks.row .deferred .data s ps = some (collect s ps) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [Callbacks.row, Callbacks.single, Option.bind_some, collect]
    change (Callbacks.row .deferred .data (ClaimFrames.after s p) ps).map _ = _
    rw [ih, Option.map_some]
    cases s.pages p <;> rfl

theorem page (s : State) (ps) :
    (∃ ts, Visits s ps ts) ∧ ∀ ts, Visits s ps ts → Tested s ps ts := by
  induction ps generalizing s with
  | nil =>
    refine ⟨⟨[], trivial⟩, ?_⟩
    intro ts ok
    cases ts
    · trivial
    · cases ok
  | cons p ps ih =>
    obtain ⟨⟨t, hit⟩, applied⟩ := (ClaimFrames.law.2 s p).2
    obtain ⟨⟨ts, ok⟩, rest⟩ := ih (ClaimFrames.after s p)
    refine ⟨⟨t :: ts, hit, ok⟩, ?_⟩
    intro ys runs
    cases ys with
    | nil => cases runs
    | cons a xs => exact ⟨applied _ runs.1, rest _ runs.2⟩

theorem copied : Runs body_copyData [] :=
  records Links.law.allUnpersistedMir.link_copyData rfl

theorem replace (ps keep : List Nat) :
    ReaderFrames.Checked body_replaceData (path keep)
      (update keep) (some ps) (replacement keep) := by
  unfold path replacement
  cases keep.isEmpty <;> exact ReaderFrames.checked Links.law.allUnpersistedMir.link_replaceData rfl

theorem lines (s : State) (rows) :
    (∃ ts, Bound s rows ts) ∧ ∀ ts, Bound s rows ts → Seen s rows ts := by
  induction rows generalizing s with
  | nil =>
    refine ⟨⟨[], trivial⟩, ?_⟩
    intro ts ok
    cases ts
    · trivial
    · cases ok
  | cons a rows ih =>
    obtain ⟨id, ps⟩ := a
    obtain ⟨⟨ts, ok⟩, rest⟩ := ih (collect s ps).state
    obtain ⟨t, copy⟩ := copied.1
    obtain ⟨⟨xs, test⟩, done⟩ := page s ps
    obtain ⟨⟨r, write⟩, store⟩ := replace ps (collect s ps).kept
    refine ⟨⟨⟨t, xs, r⟩ :: ts, copy, test, write, ok⟩, ?_⟩
    intro ys calls
    cases ys with
    | nil => cases calls
    | cons a zs =>
      obtain ⟨c, v, k, tail⟩ := calls
      exact ⟨copied.2 _ c, done _ v, store _ k, rest _ tail⟩

theorem performed (s : State) (rows) (tail : Jobs) :
    perform .deferred s (tag .data (batch rows) ++ tail) =
      (perform .deferred (result s rows).state tail).map (append (result s rows)) := by
  induction rows generalizing s with
  | nil =>
    change perform .deferred s tail = (perform .deferred s tail).map _
    cases perform .deferred s tail <;> rfl
  | cons a rows ih =>
    obtain ⟨id, ps⟩ := a
    change perform .deferred s ((.data, ps) :: (tag .data (batch rows) ++ tail)) = _
    rw [perform, collected, Option.bind_some, ih, result]
    cases perform .deferred (result (collect s ps).state rows).state tail with
    | none => rfl
    | some r =>
      simp only [Option.map_some, append, List.append_assoc, List.cons_append]

theorem law : Law :=
  fun s => ⟨collected s, fun rows => ⟨(lines s rows).1, (lines s rows).2, performed s rows⟩⟩

end MVCC.ProcessLines
