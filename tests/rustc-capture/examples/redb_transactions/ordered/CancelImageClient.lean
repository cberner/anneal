-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CancelImage

namespace MVCC.CancelImage.Client
open Writers

-- A failed resize after a drain is still a completed abort. The
-- transaction drops once, with repair set and no pending pages.
theorem partialFailure (law : Law) (why : Cause) (leak old created ps) :
    let q : UndoImage.Request := ⟨false, 44, 40, true⟩
    let r := input why q
    ∃ (i : Calls TagImage.Memory) (s : CancelCalls.Stack),
      Applied i leak old why q ps s ∧
      ¬Started i leak old why ⟨false, 44, 40, false⟩ ∧
      WriterAbort.execute (WriterAbort.start old created ps) (CancelCalls.ops s why) =
        some ⟨true, true, false, [], created, [], ps⟩ ∧ r.resize = some true := by
  intro q r
  obtain ⟨i, enter⟩ := law.1 leak old why q
  obtain ⟨run, fixed, _⟩ := law.2 _ _ _ _ _ _ enter
  obtain ⟨s, done⟩ := run ps
  refine ⟨i, s, done, ?_, ?_, rfl⟩
  · intro ok
    have clash : some false = some true :=
      congrArg Cancellation.Input.resize (fixed _ ok)
    cases clash
  · have effect := done.seen.effects created
    cases old <;> exact effect

-- An implicit drop after storage failure never takes the private
-- set. No stack for abort_inner may be spliced into this path.
theorem bypass (law : Law) (leak old ps) :
    ∃ (i : Calls TagImage.Memory) (s : CancelCalls.Stack),
      Applied i leak old .implicitDrop ⟨true, 44, 40, false⟩ ps s ∧
      i.undo = none ∧ s.undo = none := by
  obtain ⟨i, enter⟩ := law.1 leak old .implicitDrop ⟨true, 44, 40, false⟩
  obtain ⟨s, result⟩ := (law.2 _ _ _ _ _ _ enter).1 ps
  refine ⟨i, s, result, ?_, ?_⟩
  · have h := enter.undo
    cases eq : i.undo with
    | none => rfl
    | some a => rw [eq] at h; cases h.1
  · have h := result.bound.undo
    cases eq : s.undo with
    | none => rfl
    | some a => rw [eq] at h; cases h

end MVCC.CancelImage.Client
