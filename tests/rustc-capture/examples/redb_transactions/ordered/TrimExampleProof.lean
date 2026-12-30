-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimPair

namespace MVCC.TrimExample
open Reclaim Isolation PublicMap SnapshotSchedule
open PhysicalDriver.Client (bits pool vacant)

theorem law (driver : PublicDriver.Law) (drafts : DraftPages.Law) : Law := by
  have writer : PublicDriver.Run file opened vacant [.client .start] active service
      RangeLog.blank RangeLog.blank := .snoc .nil newWriter (.quiet trivial)
  obtain ⟨sweep, system, pending⟩ := DurableExample.system
  obtain ⟨call, nested⟩ := (TrimTurns.law turn).1
  refine ⟨file, pool, bits, active, service, batchInput sweep, shut, call, disk, writer, ?_⟩
  intro fail
  let b := attempt call fail
  obtain ⟨stack, op⟩ := DurableCalls.available
    ⟨sweep.source.memory, batch.queues.direct⟩ .off false [] b.route
  let a : DurableLive.Input := ⟨batchInput sweep, stack⟩
  have run : TrimLive.Ran b.selected b.log shut full cut kept := by
    cases fail <;> exact ⟨changes, nested⟩
  have legal : TrimLive.Legal file active service a shut full kept b []
      (finalState fail) (endState fail) :=
    ⟨close, system, allocated, run, pending, work sweep stack call fail, op⟩
  have done := TrimLive.law driver drafts _ _ _ _ _ _ _ _ _ _ _
    (DurableExample.ready driver) DurableExample.tracked legal
  refine ⟨stack, finalState fail, endState fail, legal, done, old, ?_, ?_, ?_, ?_,
    writer.snoc done.derived.step (.quiet trivial), ?_⟩
  · cases fail <;> exact withdrawn
  · cases fail <;> exact available
  · cases fail <;> rfl
  · cases fail <;> rfl
  · cases fail <;> exact ⟨⟨SnapshotSchedule.old, [owner]⟩, rfl, .head _, rfl⟩

end MVCC.TrimExample
