-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CommitImageClient
import SubmitImageProof
import DeferredCallsProof

namespace MVCC.CommitImage
open GuardOps (State)

theorem earlyRoute (mode stage) : (earlyReply mode stage).route = stage.route := by
  cases stage with
  | prepare e =>
    change (SubmitRun.Replies.mk e.mode false false true).route = .worker e.mode true
    cases e.mode <;> rfl
  | _ => rfl

theorem quick (q damaged) : (ReturnCode.policy q damaged).quick = q := by
  cases q <;> cases damaged <;> rfl

theorem invoke {f} {x : State} {s y t} (w : Work) {z}
    (caller : SubmitCalls.Bound w.quick x.restoredId.isSome w.replies.route z)
    (service : Services f x s y t (w.attach z)) : LiveDriver.Invoke f x s y t (w.attach z) := by
  cases w with
  | early offer mode q worker n stage =>
    obtain ⟨run, possible, inner⟩ := service
    refine ⟨run, possible, ?_, inner⟩
    change SubmitCalls.Bound (ReturnCode.policy q x.db.repair).quick
      x.restoredId.isSome stage.route z
    rw [quick, ← earlyRoute mode]
    exact caller
  | deferred flush q worker barrier pin r =>
    obtain ⟨user, mode, system, io, registered, data, handoff, result⟩ := service
    let a : DeferredLive.Input := ⟨flush, q, z, worker, barrier, pin⟩
    have valid : DeferredCalls.Bound (a.queue x) q x.restoredId.isSome
        flush.batch.stored a.stack r := ⟨io, registered, data, caller⟩
    exact ⟨⟨user, mode, system, ⟨r, valid⟩, handoff⟩, DeferredCalls.identified valid, result⟩
  | durable flush worker publish post ps p =>
    obtain ⟨user, system, transfer, run, memory, scan, inner⟩ := service
    refine ⟨user, system, transfer, run, memory, scan, inner, ?_⟩
    change SubmitCalls.Bound (ReturnCode.policy flush.batch.quick x.db.repair).quick
      x.restoredId.isSome (.worker .immediate p.failed) z
    rw [quick]
    exact caller

theorem law (driver : LiveDriver.Law) : Law := by
  refine ⟨fun _ _ => SubmitImage.law.1 _ _ _, ?_⟩
  intro M x i w start
  obtain ⟨⟨z, result⟩, _, same⟩ := SubmitImage.law.2 _ i _ _ _ start
  refine ⟨⟨z, result, ?_⟩, ?_⟩
  · intro f s y t ready service
    have called := invoke w result.bound service
    exact ⟨called, ((driver f).2 x s ready).1 y t _ called⟩
  · intro other again
    have fixed := same _ _ _ again
    exact ⟨fixed.1, fixed.2.2⟩

end MVCC.CommitImage
