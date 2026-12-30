-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CancelRunClient
import UndoRunProof

namespace MVCC.CancelRun
open TypedCalls Writers
open TagRun (proved)

theorem droppedAt (completed io failed) : (dropped completed io failed).Proven :=
  proved (c := dropped completed io failed) Links.law.allFinishMir.link_dropTx
    (Client.cleanup _ _ _)

theorem issued (leak r) : (enter leak r).Proven ∧ (exit r).Proven := by
  have link := Links.law.allFinishMir
  obtain ⟨cause, io, resize⟩ := r
  cases cause with
  | explicitAbort =>
    exact ⟨proved (c := abort (io || resize.getD false)) link.link_abort (Client.stop _),
      droppedAt true false false⟩
  | poisoned =>
    exact ⟨proved (c := forced (openTable leak) (io || resize.getD false))
      link.link_checkedCommit (Client.poisoned _ _), droppedAt true false false⟩
  | implicitDrop =>
    exact ⟨droppedAt false io (io || resize.getD false), UndoRun.latch io⟩

theorem called (leak r t) :
    Uses (CancelCalls.body r.cause) (CancelCalls.path leak r) t ↔ (enter leak r).Seen t := by
  have issuedAt := ((issued leak r).1.2.1 t)
  obtain ⟨cause, io, resize⟩ := r
  cases cause with
  | poisoned => cases leak <;> exact issuedAt
  | implicitDrop => cases io <;> exact issuedAt
  | explicitAbort => exact issuedAt

theorem destructor (r t) : CancelCalls.Exit r t ↔ (exit r).Seen t := by
  have issuedAt := (issued .clear r).2.2.1 t
  obtain ⟨cause, io, resize⟩ := r
  cases cause <;> exact issuedAt

theorem nested (old ps r u) : CancelCalls.Undo old ps r u ↔ Nested old ps r u := by
  unfold CancelCalls.Undo Nested
  cases CancelCalls.skip r <;> cases u <;> first | exact Iff.rfl | exact UndoRun.bound _ _ _ _ _

theorem bound (leak old ps r s) :
    CancelCalls.Bound leak old ps r s ↔ Completed leak old ps r s := by
  have first := called leak r s.outer
  have last := destructor r s.exit
  have cleanup := nested old ps r s.undo
  exact ⟨fun h => ⟨first.mp h.outer, last.mp h.exit, cleanup.mp h.undo⟩,
    fun h => ⟨first.mpr h.called, last.mpr h.dropped, cleanup.mpr h.cleanup⟩⟩

theorem law : Law := ⟨issued, bound⟩

end MVCC.CancelRun
