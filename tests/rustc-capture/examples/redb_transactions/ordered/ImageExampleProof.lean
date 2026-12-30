-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ImageExampleClient
import DurableExampleProof
import OpenImageProof
import CommitImageProof

namespace MVCC.ImageExample
open Isolation PublicMap SnapshotSchedule DurableExample
open PhysicalDriver.Client (bits pool vacant)
open RangeLog (blank)

theorem law (live : LiveDriver.Law) : Law := by
  have init := (live file).1 pool bits disk
  let r : ReadService.Replies := ⟨false, false, false⟩
  have fits : ReadService.Fits empty (.build true) := by
    change 0 < 18446744073709551615
    decide
  obtain ⟨i, start⟩ := ((OpenImage.law live).1 empty (.build true)).mpr ⟨.inr rfl, fits⟩
  obtain ⟨read, acquired⟩ :=
    ((OpenImage.law live).2 _ _ _ empty i r start).2.2 file vacant init
  have firstStep : LiveDriver.Run file empty vacant
      [beginRead empty vacant read] opened vacant blank blank :=
    .snoc .nil ⟨(ReadService.law.1 _ _ _).mpr acquired.checked.1, rfl, rfl⟩ (.quiet trivial)
  have past : LiveDriver.Run file empty vacant
      [beginRead empty vacant read, write empty vacant active service] active service blank blank :=
    firstStep.snoc ⟨trivial, newWriter⟩ (.quiet trivial)
  have began := (((live file).2 _ _ init).2 _ _ _ _ _ past).ready
  obtain ⟨sweep, system, pending⟩ := DurableExample.system
  refine ⟨file, pool, bits, i, read, active, service, input sweep, disk, start,
    acquired, ?_⟩
  intro c
  obtain ⟨body, used⟩ := DurableCalls.available
    ⟨sweep.source.memory, batch.queues.direct⟩ .off false [] c.path
  let job := CommitImage.Work.durable (input sweep) body.durable body.publish body.post [] c.path
  obtain ⟨calls, initial⟩ := (CommitImage.law live).1 active job
  obtain ⟨stack, reply⟩ := ((CommitImage.law live).2 _ _ calls job initial).1
  let frames := { body with submit := stack }
  have localCalls : CommitImage.Services file active service (outcome c) (output c)
      (job.attach stack) :=
    ⟨close, system, pending, DurableExample.work sweep frames c,
      used.memory, used.post, used.worker⟩
  have seen := reply.driver file service (outcome c) (output c) began localCalls
  have final := past.snoc seen.1 (.quiet trivial)
  have failed : SubmitCalls.invalidated stack = c.failed := by
    rw [reply.caller.invalid]
    cases c <;> rfl
  refine ⟨body.durable, body.publish, body.post, calls, stack, outcome c, output c, initial,
    reply, localCalls, ?_, failed, ?_, ?_, ?_, ((live file).2 _ _ init).2 _ _ _ _ _ final⟩
  · rw [reply.caller.returned, failed]
  · cases c <;> rfl
  · cases c <;> rfl
  · cases c <;> exact ⟨⟨old, [owner]⟩, rfl, .head _, rfl⟩

end MVCC.ImageExample
