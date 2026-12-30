-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredImageClient
import DeferredDeviceProof
import BarrierImageProof
import CommitImageProof

namespace MVCC.DeferredImage
open Outcome DeferredCalls

theorem late (r) : (replies r).late = branch r := by
  cases r with
  | register p => cases p <;> rfl
  | _ => rfl

theorem law (driver : LiveDriver.Law) : Law := by
  constructor
  · intro a x q r
    obtain ⟨caller, hs⟩ := SubmitImage.law.1 q x.restoredId.isSome (outer r)
    obtain ⟨inner, hw⟩ := (DeferredDevice.law (DeferredLive.streams a x)
      a.batch.stored.data (replies r)).available
    obtain ⟨memory, hm⟩ := BarrierImage.law.1 (io r)
    obtain ⟨pin, hp⟩ := available a.batch.stored.more r
    exact ⟨⟨caller, inner, memory, pin⟩, hs, hw, hm, hp⟩
  intro a x q r M W B i start
  obtain ⟨⟨outerCall, caller⟩, _, submitOnly⟩ := SubmitImage.law.2 _ i.submit _ _ _ start.submit
  obtain ⟨⟨memoryCall, memory⟩, _, memoryOnly⟩ :=
    BarrierImage.law.2 _ i.barrier _ start.barrier
  obtain ⟨pin, hp, called⟩ := added start.pin
  have run : DeviceCall.Valid (worker a x r) :=
    DeferredDevice.law (DeferredLive.streams a x) a.batch.stored.data (replies r)
  obtain ⟨inner, used⟩ := run.records
  have workerCall := run.bound W i.worker start.returning inner used
  let s : Stack := ⟨outerCall, inner, memoryCall, pin⟩
  have bound : Bound (DeferredLive.streams a x) q x.restoredId.isSome a.batch.stored s r := by
    refine ⟨memory.used, called, ?_, caller.bound⟩
    rw [← late]
    exact used
  have decoded := identified bound
  refine ⟨⟨s, caller, workerCall, memory, hp, decoded, ?_, ?_⟩, ?_⟩
  · rw [caller.returned, caller.invalid]
    have reply := workerCall.result.1
    change _ = TagRun.Cell.result (replies r).late.failed at reply
    rw [late] at reply
    exact reply
  · intro f src out init user mode system settle
    let u := input a q s
    have handoff : u.handoff x out := by
      unfold DeferredLive.Input.handoff
      change decode u.stack = _ at decoded
      rw [decoded]
      exact settle
    have call : LiveDriver.Invoke f x src (u.world x r) out (.deferred u r) :=
      ⟨⟨user, mode, system, ⟨r, bound⟩, handoff⟩, decoded, rfl⟩
    exact ⟨call, ((driver f).2 x src init).1 _ _ _ call⟩
  · intro k other again
    exact ⟨(submitOnly _ _ _ again.submit).1,
      same start.pin again.pin (memoryOnly _ again.barrier)⟩

end MVCC.DeferredImage
