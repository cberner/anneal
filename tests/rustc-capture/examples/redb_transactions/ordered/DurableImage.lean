-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CommitImage
import DurableDevice
import PublishImage

namespace MVCC.DurableImage
open Reclaim PublicMap DurableCalls
open GuardOps (State)

def worker (a : FlushCalls.Input) (x : State) (p : Path) :=
  DurableDevice.request (DurableLive.streams a) ⟨a.batch.quick, x.db.repair, p.io, p.reply⟩

def outer (p : Path) : SubmitRun.Replies := ⟨.immediate, false, false, p.failed⟩

structure Calls (M W : Type) where
  submit : SubmitImage.Calls M
  worker : DeviceCall.Invocation W DurableDevice.State
  memory : TagImage.Invocation M
  post : Option PostCalls.Stack

abbrev Sample := Calls TagImage.Memory (ReplayDevice.Tracked DurableDevice.State)

variable {M W : Type}

-- The epilogue is still a nested service. Keep the callback prefix
-- together with its return, even if extraction failed midway.
structure Started (a : FlushCalls.Input) (x : State) (ps : List Nat) (p : Path)
    (i : Calls M W) : Prop where
  submit : SubmitImage.Started i.submit a.batch.quick x.restoredId.isSome (outer p)
  returning : DeviceCall.Started (worker a x p) i.worker
  memory : PublishImage.Started i.memory a.batch.quick p
  post : PostCalls.Bound ps p.post i.post

structure Applied (a : FlushCalls.Input) (x : State) (ps : List Nat) (p : Path)
    (i : Calls M W) (s : Stack) : Prop where
  submit : SubmitImage.Applied i.submit a.batch.quick x.restoredId.isSome (outer p) s.submit
  workerCall : DeviceCall.Bound (worker a x p) i.worker s.durable
  memory : PublishImage.Applied i.memory a.batch.quick p s.publish
  post : s.post = i.post ∧ PostCalls.Seen ps p.post i.post
  result : (i.worker.view.read i.worker.input.after).tags.locals 0 =
    i.submit.outer.output.result
  live : ∀ f src y out, LiveDriver.Ready f x src →
    a.User f x src → a.SystemBatch f x src .immediate →
    let u := DurableLive.Input.mk a s
    u.transfer x → DurableLive.Service f x u ps p y out →
    LiveDriver.Invoke f x src y out (.durable u ps p) ∧
      LiveDriver.Checked f ⟨x, src, .durable u ps p, y, out⟩ ∧
      ReleaseScan.releases i.post = ps

-- In particular, a caller error is insufficient to change an
-- observed late failure into a failed storage write or vice versa.
def Law :=
  (∀ a x ps p, ∃ i : Sample, Started a x ps p i) ∧
  ∀ a x ps p M W (i : Calls M W), Started a x ps p i →
    (∃ s, Applied a x ps p i s) ∧
    ∀ qs q, Started a x qs q i →
      q.io = p.io ∧ q.error = p.error ∧ q.reply = p.reply ∧ q.failed = p.failed

end MVCC.DurableImage
