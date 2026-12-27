-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CommitCode

namespace MVCC.CommitCode

theorem flushed : Flush := rfl

theorem changed : Changes := by
  refine ⟨rfl, rfl, ?_⟩
  intro c d
  cases c with
  | nil => rfl
  | cons n t =>
    have empty : (n :: t).isEmpty = false := rfl
    unfold touched
    rw [empty]
    rfl

theorem dispatch : Dispatch := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, changed⟩, ?_, ?_⟩
  · intro changed mode
    cases changed <;> cases mode <;> rfl
  · intro repair restore
    refine ⟨?_, ?_, ?_⟩
    · cases repair <;> cases restore <;> rfl
    · cases repair <;> cases restore <;> rfl
    · intro mode failed
      cases repair <;> cases restore <;> cases mode <;> cases failed <;> rfl

theorem durable : Durable :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem deferred : Deferred := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro hasData
  cases hasData <;> rfl

-- Only the callback's presence affects freed_any. A page number is
-- never read by the continuation, even when the list has duplicates.
theorem afterNonempty (bounded : Bool) (p : Nat) (ps : List Nat)
    (stop : Option Nat) (ds : List Nat) :
    afterSweep bounded (p :: ps) stop ds = afterSweep bounded [0] stop ds := by
  unfold afterSweep
  have ran : ∀ v, flagged (p :: ps) v = flagged [0] v := fun _ => rfl
  simp only [ran, List.isEmpty_cons]

theorem extraCommit : Epilogue := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro pages
    cases pages <;> rfl
  · intro bounded
    cases bounded <;> rfl
  · intro bounded p ps
    unfold epiloguePath
    rw [afterNonempty, afterNonempty bounded p ps, afterNonempty bounded p ps]
    cases bounded <;> exact ⟨rfl, rfl, rfl⟩

theorem registration : Registration := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro more
  cases more <;> rfl

theorem clearing : Clearing := ⟨rfl, rfl, rfl⟩

theorem tracking : Tracking := by
  refine ⟨registration, clearing, ?_, ?_⟩
  · intro id base more
    cases more <;> rfl
  · intro entries
    induction entries with
    | nil => rfl
    | cons e rest ih =>
      rw [unpin, clearing.2.2, ih]
      rfl

theorem footprint : Footprint :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

theorem law : Law :=
  ⟨flushed, dispatch, durable, deferred, extraCommit, footprint, tracking⟩

end MVCC.CommitCode
