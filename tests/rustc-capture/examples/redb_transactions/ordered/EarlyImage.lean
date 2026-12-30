-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyDevice
import CommitImage

namespace MVCC.EarlyImage
open EarlyCalls ReturnCode
open GuardOps (State)

structure Calls (M W : Type) where
  submit : SubmitImage.Calls M
  worker : Option (DeviceCall.Invocation W EarlyDevice.State)

abbrev Sample := Calls TagImage.Memory (ReplayDevice.Tracked EarlyDevice.State)

variable {M W : Type}

-- n counts completed stores or pushes. An error before the first
-- iteration cannot be used to justify a nonempty prefix.
def Fits (m : Durability) (n : Nat) : Stage → Prop
  | .directory => n = 0
  | .record => n = 0 ∧ m = .immediate
  | .prepare e => EarlyDevice.turns n e = n ∧ m = e.mode

def Enter (r : Repair) (n : Nat) : Stage → Option (DeviceCall.Invocation W EarlyDevice.State) →
    Prop
  | .directory, none | .record, none => True
  | .prepare e, some i => DeviceCall.Started (EarlyDevice.request n r e) i
  | _, _ => False

structure Started (x : State) (m : Durability) (q : Bool) (n : Nat) (stage : Stage)
    (i : Calls M W) : Prop where
  count : Fits m n stage
  possible : stage.possible (policy q x.db.repair) = true
  submit : SubmitImage.Started i.submit q x.restoredId.isSome (CommitImage.earlyReply m stage)
  worker : Enter (policy q x.db.repair) n stage i.worker

def Linked (r : Repair) (n : Nat) : Stage → Option (DeviceCall.Invocation W EarlyDevice.State) →
    Option TypedCalls.Call → Prop
  | .directory, none, none | .record, none, none => True
  | .prepare e, some i, some t => DeviceCall.Bound (EarlyDevice.request n r e) i t
  | _, _, _ => False

structure Applied (x : State) (m : Durability) (q : Bool) (n : Nat) (stage : Stage)
    (i : Calls M W) (s : Stack) : Prop where
  count : s.turns = n
  submit : SubmitImage.Applied i.submit q x.restoredId.isSome
    (CommitImage.earlyReply m stage) s.submit
  worker : Linked (policy q x.db.repair) n stage i.worker s.worker
  bound : Bound (policy q x.db.repair) x.restoredId.isSome stage s
  seen : Seen (policy q x.db.repair) x.restoredId.isSome stage s
  failed : i.submit.outer.output.result = .result true
  live : ∀ f src offer y out, LiveDriver.Ready f x src →
    EarlyLive.Service f x src n offer m stage y out →
    let a := EarlyLive.Input.mk offer m q s
    LiveDriver.Invoke f x src y out (.early a stage) ∧
      LiveDriver.Checked f ⟨x, src, .early a stage, y, out⟩

-- Recover the exact failing site and completed iteration count.
-- Source block 15 alone, for example, is ambiguous across workers.
def Law :=
  (∀ x m q n stage, (∃ i : Sample, Started x m q n stage i) ↔
    Fits m n stage ∧ stage.possible (policy q x.db.repair) = true) ∧
  ∀ x m q n stage M W (i : Calls M W), Started x m q n stage i →
    (∃ s, Applied x m q n stage i s) ∧
    ∀ mode k a b, Started x mode k a b i → k = q ∧ a = n ∧ b = stage

end MVCC.EarlyImage
