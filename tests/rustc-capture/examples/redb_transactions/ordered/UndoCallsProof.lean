-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoRecords

namespace MVCC.UndoCalls
open TypedCalls MirEvidenceFinishMir WriterAbort

variable {old io : Bool} {resize : Option Bool} {ps : List Nat} {s : Stack}

theorem checked {t} (used : Uses body_checkLatch (latch io) t) : read t = some io := by
  have latchOk := Cancellation.readLatch io
  have played := (check io).2 _ used
  rw [Links.law.allFinishMir.link_checkLatch.events] at played
  rw [Cancellation.check, show Flow.trace FinishMir.checkLatch
    (if io then [1, 0] else [0]) = some t.events from played] at latchOk
  exact latchOk

theorem spent {d} (ok : Drained ps resize io d) :
    Freed ps resize io d ∧
    (if io then some [] else WriterAbort.growth resize) = some (more d) := by
  cases io with
  | true =>
    cases d with
    | none => exact ⟨trivial, rfl⟩
    | some => cases ok
  | false =>
    cases d with
    | none => cases ok
    | some d =>
      have ran := (growth resize).2 _ ok.2
      have ret := growthResult resize
      rw [ran, Option.bind_some] at ret
      refine ⟨⟨RollFrames.seen ok.1, ret⟩, ?_⟩
      change logs body_rollGrowth (adjust resize) [] = _
      rw [logs, ran]
      rfl

theorem seen (ok : Bound old io resize ps s) : Seen old io resize ps s := by
  have work := (main io resize).2 _ ok.work
  have ret := reply io resize
  rw [work, Option.bind_some] at ret
  have final := (repair old io resize).2 _ ok.repair
  have output := spent ok.drain
  refine ⟨checked ok.check, output.1, ret, ?_⟩
  unfold undo
  rw [output.2, Option.bind_some]
  change (logs body_rollback (rollback io resize) (more s.drain)).bind
    (fun inner => logs body_repair (flag old io resize) inner) = _
  rw [logs, work, Option.map_some, Option.bind_some, logs, final]
  rfl

theorem law : Law := fun _ _ _ _ => ⟨available _ _ _ _, fun _ => seen⟩

end MVCC.UndoCalls
