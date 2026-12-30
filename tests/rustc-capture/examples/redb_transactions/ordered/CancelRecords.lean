-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CancelCallsClient
import UndoCallsProof

namespace MVCC.CancelCalls
open Writers TypedCalls MirEvidenceFinishMir

variable {leak : Leak} {old : Bool} {pages : List Nat} {r : Cancellation.Input} {s : Stack}

theorem paths (leak : Leak) (r : Cancellation.Input) :
    Runs (body r.cause) (path leak r) := by
  cases r with
  | mk why io resize =>
    cases why with
    | explicitAbort => exact records Links.law.allFinishMir.link_abort rfl
    | poisoned =>
      apply records Links.law.allFinishMir.link_checkedCommit
      dsimp only [path]
      cases failed ⟨.poisoned, io, resize⟩ <;> cases leak <;> rfl
    | implicitDrop =>
      apply records Links.law.allFinishMir.link_dropTx
      cases io with
      | true => rfl
      | false =>
        dsimp only [path, failed]
        cases resize.getD false <;> rfl

theorem completed : Runs body_dropTx [1] := records Links.law.allFinishMir.link_dropTx rfl

theorem exit (r : Cancellation.Input) : ∃ t, Exit r t := by
  unfold Exit
  cases r.cause with
  | implicitDrop => exact (UndoCalls.check r.io).1
  | _ => exact completed.1

theorem inner (old pages r) : ∃ u, Undo old pages r u := by
  unfold Undo
  cases skip r with
  | true => exact ⟨none, trivial⟩
  | false =>
    obtain ⟨t, ok⟩ := UndoCalls.available old r.io r.resize pages
    exact ⟨some t, ok⟩

theorem available (leak old pages r) : ∃ s, Bound leak old pages r s := by
  obtain ⟨t, ran⟩ := (paths leak r).1
  obtain ⟨d, last⟩ := exit r
  obtain ⟨u, ok⟩ := inner old pages r
  exact ⟨⟨t, d, u⟩, ran, last, ok⟩

theorem outer (ok : Bound leak old pages r s) :
    WriterAbort.outer leak r = some s.outer.events := by
  have ran := (paths leak r).2 _ ok.outer
  cases r with
  | mk why io resize => cases why <;> exact ran

theorem checked {d} (ok : Exit r d) : Checked r d := by
  unfold Exit at ok
  unfold Checked
  cases h : r.cause with
  | implicitDrop =>
    rw [h] at ok
    exact UndoCalls.checked ok
  | explicitAbort | poisoned =>
    rw [h] at ok
    have taken := WriterAbort.completedCleanup
    rw [WriterAbort.completed, WriterAbort.logs, completed.2 _ ok, Option.map_some] at taken
    exact Option.some.inj taken

theorem rolled {u} (ok : Undo old pages r u) : Rolled old pages r u := by
  unfold Undo at ok
  unfold Rolled
  cases h : skip r <;> rw [h] at ok
  · cases u with
    | none => cases ok
    | some => exact UndoCalls.seen ok
  · cases u <;> exact ok

end MVCC.CancelCalls
