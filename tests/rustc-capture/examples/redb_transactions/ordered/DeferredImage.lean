-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CommitImage
import DeferredDevice
import BarrierImage

namespace MVCC.DeferredImage
open Reclaim Isolation PublicMap Outcome DeferredCalls
open GuardOps (State)

-- Supply the memory and tracker replies, together with this writer's
-- service inputs. The worker's error, loop lengths, pin record, memory
-- record and commit stack are all outputs.
def replies : Deferred → DeferredDevice.Replies
  | .io => ⟨true, false, false⟩
  | .lookup => ⟨false, true, false⟩
  | .register p => ⟨false, false, p.failed⟩

def worker (a : FlushCalls.Input) (x : State) (r : Deferred) :=
  DeferredDevice.request (DeferredLive.streams a x) a.batch.stored.data (replies r)

def outer (r : Deferred) : SubmitRun.Replies :=
  ⟨.deferred, false, false, (branch r).failed⟩

structure Calls (M W B : Type) where
  submit : SubmitImage.Calls M
  worker : DeviceCall.Invocation W DeferredDevice.State
  barrier : BarrierImage.CallOf B
  pin : Option (TagImage.Invocation M)

abbrev Sample := Calls TagImage.Memory (ReplayDevice.Tracked DeferredDevice.State)
  (ReplayDevice.Tracked BarrierRun.State)

variable {M W B : Type}

def Adding (more : Bool) : Deferred → Option (TagImage.Invocation M) → Prop
  | .register p, some i => TagImage.Accepts i (PinRun.register more p)
  | .io, none | .lookup, none => True
  | _, _ => False

def Added (more : Bool) : Deferred → Option (TagImage.Invocation M) →
    Option TypedCalls.Call → Prop
  | .register p, some i, some t => TagImage.Bound i (PinRun.register more p) t
  | .io, none, none | .lookup, none, none => True
  | _, _, _ => False

structure Started (a : FlushCalls.Input) (x : State) (q : Bool) (r : Deferred)
    (i : Calls M W B) : Prop where
  submit : SubmitImage.Started i.submit q x.restoredId.isSome (outer r)
  returning : DeviceCall.Started (worker a x r) i.worker
  barrier : BarrierImage.Started i.barrier (io r)
  pin : Adding a.batch.stored.more r i.pin

def input (a : FlushCalls.Input) (q : Bool) (s : Stack) : DeferredLive.Input := ⟨a, q, s⟩

-- The nested invocations and primitive service frames still come
-- from the ABI. No caller path or decoded stack is a premise.
structure Applied (a : FlushCalls.Input) (x : State) (q : Bool) (r : Deferred)
    (i : Calls M W B) (s : Stack) : Prop where
  submit : SubmitImage.Applied i.submit q x.restoredId.isSome (outer r) s.submit
  workerCall : DeviceCall.Bound (worker a x r) i.worker s.deferred
  barrier : BarrierImage.Applied i.barrier (io r) s.barrier
  pin : Added a.batch.stored.more r i.pin s.pin
  decoded : decode s = some r
  result : (i.worker.view.read i.worker.input.after).tags.locals 0 =
    i.submit.outer.output.result
  live : ∀ f src out, LiveDriver.Ready f x src →
    a.User f x src → allowed x .deferred → a.SystemBatch f x src .deferred →
    DeferredLive.settle a x out r →
    let u := input a q s
    let y := u.world x r
    LiveDriver.Invoke f x src y out (.deferred u r) ∧
      LiveDriver.Checked f ⟨x, src, .deferred u r, y, out⟩

def Law :=
  (∀ a x q r, ∃ i : Sample, Started a x q r i) ∧
  ∀ a x q r M W B (i : Calls M W B), Started a x q r i →
    (∃ s, Applied a x q r i s) ∧
    ∀ k other, Started a x k other i → k = q ∧ other = r

end MVCC.DeferredImage
