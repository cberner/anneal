-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableImageClient
import DurableDeviceProof
import PublishImageProof
import CommitImageProof
import PostCallsProof

namespace MVCC.DurableImage
open DurableCalls

theorem law (driver : LiveDriver.Law) : Law := by
  constructor
  · intro a x ps p
    obtain ⟨caller, hs⟩ := SubmitImage.law.1 a.batch.quick x.restoredId.isSome (outer p)
    obtain ⟨inner, hw⟩ := (DurableDevice.law (DurableLive.streams a)
      ⟨a.batch.quick, x.db.repair, p.io, p.reply⟩).available
    obtain ⟨memory, hm⟩ := PublishImage.law.1 a.batch.quick p
    obtain ⟨post, hp⟩ := (PostCalls.law ps p.post).1
    exact ⟨⟨caller, inner, memory, post⟩, hs, hw, hm, hp⟩
  intro a x ps p M W i start
  obtain ⟨⟨outerCall, caller⟩, _⟩ := SubmitImage.law.2 _ i.submit _ _ _ start.submit
  obtain ⟨⟨memoryCall, memory⟩, _, fixed⟩ :=
    PublishImage.law.2 _ i.memory _ _ start.memory
  have post := (PostCalls.law ps p.post).2 _ start.post
  have run : DeviceCall.Valid (worker a x p) :=
    DurableDevice.law (DurableLive.streams a) ⟨a.batch.quick, x.db.repair, p.io, p.reply⟩
  obtain ⟨inner, used⟩ := run.records
  have workerCall := run.bound W i.worker start.returning inner used
  let s : Stack := ⟨outerCall, inner, memoryCall, i.post⟩
  refine ⟨⟨s, caller, workerCall, memory, ⟨rfl, post⟩, ?_, ?_⟩, ?_⟩
  · rw [caller.returned, caller.invalid]
    exact workerCall.result.1
  · intro f src y out init user system u transfer service
    have bound : Bound u.queue (u.repair x) x.restoredId.isSome ps p s := by
      refine ⟨?_, start.post, used, ?_⟩
      · change TypedCalls.Uses _ (p.memory (ReturnCode.policy a.batch.quick x.db.repair).quick) _
        rw [CommitImage.quick]
        exact memory.used
      · change SubmitCalls.Bound (ReturnCode.policy a.batch.quick x.db.repair).quick
          x.restoredId.isSome (.worker .immediate p.failed) s.submit
        rw [CommitImage.quick]
        exact caller.bound
    have call : LiveDriver.Invoke f x src y out (.durable u ps p) :=
      ⟨user, system, transfer, service, bound⟩
    have checked := ((driver f).2 x src init).1 _ _ _ call
    have observed : DurableLive.Derived f x src u y out ps p := checked.observed
    exact ⟨call, checked, observed.released⟩
  · intro qs q again
    obtain ⟨io, err⟩ := fixed _ _ again.memory
    have other := (PostCalls.law qs q.post).2 _ again.post
    have out := Option.some.inj (other.1.symm.trans post.1)
    have eq : q.reply = p.reply := congrArg (Option.map ReturnCode.Report.failed) out
    exact ⟨io, err, eq, by rw [Path.failed, Path.failed, io, eq]⟩

end MVCC.DurableImage
