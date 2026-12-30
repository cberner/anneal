-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostDevice
import DeferredImage

namespace MVCC.PostImage
open Outcome PostCalls

structure Extra (M B : Type) where
  barrier : BarrierImage.CallOf B
  pin : Option (TagImage.Invocation M)

structure Calls (M W C B : Type) where
  worker : PostDevice.Call W
  callbacks : List (AfterRelease.Call C)
  extra : Option (Extra M B)

abbrev Sample := Calls TagImage.Memory TagRun.State (ReplayDevice.Tracked ClaimDevice.State)
  (ReplayDevice.Tracked BarrierRun.State)

variable {M W C B : Type}

def Saving : Job → Option (Extra M B) → Prop
  | .save _ io stored pin, some i => BarrierImage.Started i.barrier io ∧
    DeferredImage.Adding stored (registration io pin) i.pin
  | .flush, none | .store, none | .checksum, none => True
  | _, _ => False

def Finished : Job → Option (Extra M B) → Option Commit → Prop
  | .save _ io stored pin, some i, some t => BarrierImage.Applied i.barrier io t.barrier ∧
    DeferredImage.Added stored (registration io pin) i.pin t.register
  | .flush, none, none | .store, none, none | .checksum, none, none => True
  | _, _, _ => False

-- On failure there is no output vector. Keep the exact callback
-- prefix supplied by the table operation in ReleaseScan instead.
def Runs (ps : List Nat) (b : Bool) (a : PostDevice.Action) (i : Calls M W C B) :=
  AfterRelease.Batch i.callbacks ps ∧ PostDevice.Started i.worker b a

def Started (ps : List Nat) : Sweep → Option (Calls M W C B) → Prop
  | .off, none => ps = []
  | .extract b, some i => Runs ps b (.extract (!ps.isEmpty)) i ∧ i.extra = none
  | .empty b, some i => ps = [] ∧ Runs ps b .empty i ∧ i.extra = none
  | .freed b p rest job, some i =>
    ps = p :: rest ∧ Runs ps b (.attempt (afterJob job)) i ∧ Saving job i.extra
  | _, _ => False

structure Linked (b : Bool) (a : PostDevice.Action) (i : Calls M W C B) (s : Stack) : Prop where
  worker : PostDevice.Bound i.worker b a
  calls : AfterRelease.Fired i.callbacks s.worker.calls
  path : ControllerPath.decisions i.worker.blocks = Slots.bit b :: s.worker.resumed.path
  flag : s.worker.flag = .lit (Slots.bit (PostDevice.answers a).changed)

def Observed (ps : List Nat) :
    Sweep → Option (Calls M W C B) → Option Stack → Prop
  | .off, none, none => True
  | .extract b, some i, some s => Linked b (.extract (!ps.isEmpty)) i s
  | .empty b, some i, some s => Linked b .empty i s
  | .freed b _ _ job, some i, some s =>
    Linked b (.attempt (afterJob job)) i s ∧ Finished job i.extra s.memory
  | _, _, _ => False

structure Applied (ps : List Nat) (a : Sweep) (i : Option (Calls M W C B))
    (s : Option Stack) : Prop where
  callbacks : pages ps a = ps
  calls : Bound ps a s
  seen : Seen ps a s
  observed : Observed ps a i s

def Law :=
  (∀ ps a, (∃ i : Option Sample, Started ps a i) ↔ pages ps a = ps) ∧
  ∀ M W C B (i : Option (Calls M W C B)) ps a, Started ps a i →
    (∃ s, Applied ps a i s) ∧
    (∀ s, Bound ps a s → Applied ps a i s) ∧
    ∀ qs other, Started qs other i → qs = ps ∧ response other = response a

end MVCC.PostImage
