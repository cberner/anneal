-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OpenImage
import EarlyImage
import ReleaseImage
import CancelImage
import DurableImage
import PostImage
import SweepStop

namespace MVCC.ReturningCall
open Isolation Reclaim PublicMap
open GuardOps (State attempt)

-- Store the returning machines, not the call stacks to be proved.
-- Machines may differ between operations and between nested calls.
structure Disk (M W A V C B : Type) where
  submit : SubmitImage.Calls M
  worker : DeviceCall.Invocation W DurableDevice.State
  memory : TagImage.Invocation M
  post : Option (PostImage.Calls A V C B)

variable {M W A V C B : Type}

def Disk.attach (d : Disk M W A V C B) (z : Option PostCalls.Stack) :
    DurableImage.Calls M W := ⟨d.submit, d.worker, d.memory, z⟩

structure Publishing (f : File) (x : State) (s : ServiceOps.State) (y : State)
    (t : ServiceOps.State) (a : FlushCalls.Input) (ps : List Nat) (p : DurableCalls.Path)
    (i : Disk M W A V C B) (scan : SweepHandoff.Invocation) : Prop where
  submit : SubmitImage.Started i.submit a.batch.quick x.restoredId.isSome (DurableImage.outer p)
  returning : DeviceCall.Started (DurableImage.worker a x p) i.worker
  memory : PublishImage.Started i.memory a.batch.quick p
  post : PostImage.Started ps p.post i.post
  user : a.User f x s
  system : SweepHandoff.Closing f x s a .immediate scan
  transfer : DurableRows.Bound (a.world x) a.sweep.source a.sweep.data
  effects : DurableLive.Effects f x a ps p y t

inductive Call : Type 1 where
  | service (e : Event Rows)
  | acquire {M N E : Type} (i : OpenImage.Calls M N E) (r : ReadService.Replies)
  | shared (index : Nat) (g : Registration Rows) (h : Handle)
  | release {M N E : Type} (index : Nat) (g : Registration Rows) (h : Handle)
      (i : ReleaseImage.Calls M N E)
  | early {M W : Type} (i : EarlyImage.Calls M W) (a : Draft Rows) (m : Durability)
      (q : Bool) (n : Nat) (stage : EarlyCalls.Stage)
      (scan : Option SweepStop.Scan)
  | deferred {M W B : Type} (i : DeferredImage.Calls M W B)
      (a : FlushCalls.Input) (q : Bool) (r : Outcome.Deferred) (scan : SweepHandoff.Invocation)
  | durable {M W A V C B : Type} (i : Disk M W A V C B)
      (a : FlushCalls.Input) (ps : List Nat) (p : DurableCalls.Path)
      (scan : SweepHandoff.Invocation)
  | cancel {M : Type} (i : CancelImage.Calls M) (a : CancelImage.Job)
      (why : Writers.Cause) (q : UndoImage.Request)

def input (x : State) : Call → Driver.Input Rows
  | .service e => .client e
  | .acquire _ r => .client (.read (attempt x (r.attempt x)).1)
  | .shared j _ h | .release j _ h _ => .client (.read (.drop j h))
  | .early _ a m q _ stage _ => .commit a q (EarlyLive.request m stage)
  | .deferred _ a q r _ => .commit a.offered q (.barrier a.batch.stored r)
  | .durable _ a _ p _ => .commit a.offered a.batch.quick p.request
  | .cancel _ a why q => .cancel { a.writer with allocated := a.work.ledger.members }
      (CancelImage.input why q)

-- Only ordinary operations use the public service directly. It
-- cannot supply begin_read, destruction or a transaction outcome.
def Admitted (f : File) (x : State) (s : ServiceOps.State) (y : State)
    (t : ServiceOps.State) : Call → Prop
  | .service e => LiveDriver.Ordinary e ∧ PublicDriver.Invoke f x s (.client e) y t
  | .acquire i r => OpenImage.Started x i (r.attempt x) ∧
    y = (attempt x (r.attempt x)).2 ∧ t = s
  | .shared j g h => x.db.readers.active j = some g ∧ h ∈ g.users ∧
    y = ReleaseLive.released x j g h ∧ t = s ∧ (Readers.rest g h).isEmpty = false
  | .release j g h i => x.db.readers.active j = some g ∧ h ∈ g.users ∧
    y = ReleaseLive.released x j g h ∧ t = s ∧ (Readers.rest g h).isEmpty = true ∧
    ReleaseImage.Started i (ReleaseLive.active y g.snap.id) ((GuardOps.others x).persistent g.snap.id)
  | .early i a m q n stage scan => EarlyImage.Started x m q n stage i ∧
    SweepStop.Service scan f x s n a m stage y t
  | .deferred i a q r scan => DeferredImage.Started a x q r i ∧
    a.User f x s ∧ allowed x .deferred ∧ SweepHandoff.Closing f x s a .deferred scan ∧
    DeferredLive.settle a x t r ∧ y = DeferredLive.finish a x r
  | .durable i a ps p scan => Publishing f x s y t a ps p i scan
  | .cancel i a why q => CancelImage.Started i x.db.leak x.db.repair why q ∧
    ∃ u, CancelImage.Services f x s a (CancelImage.input why q) u ∧
      y = Driver.rolled x a.writer a.work (CancelImage.input why q) ∧ t = { s with alloc := u }

-- Keep the invocation-to-record relation available to the client
-- after the step has been lifted into a history.
def Linked (f : File) (x : State) (s : ServiceOps.State) (y : State) (t : ServiceOps.State)
    (z : LiveDriver.Record) : Call → Prop
  | .service e => z = .service e
  | .acquire i r => ∃ u, z = .acquire u (r.attempt x) ∧ OpenImage.Returned f x s i (r.attempt x) u
  | .shared j g h => z = .release j g h none
  | .release j g h i =>
    let y := ReleaseLive.released x j g h
    ∃ u, z = .release j g h (some u) ∧ ReleaseImage.Bound i (ReleaseLive.active y g.snap.id)
      ((GuardOps.others x).persistent g.snap.id) u
  | .early i a m q n stage scan =>
    EarlyLive.WithScan (SweepStop.Seen scan) f x s n a m stage y t ∧
    ∃ u, z = .early ⟨a, m, q, u⟩ stage ∧ EarlyImage.Applied x m q n stage i u
  | .deferred i a q r scan =>
    ∃ h p u, SweepHandoff.Complete x s a .deferred scan h p ∧
      z = .deferred ⟨SweepHandoff.attach a h p, q, u⟩ r ∧
      DeferredImage.Applied (SweepHandoff.attach a h p) x q r i u
  | .durable i a ps p scan =>
    ∃ h k u, SweepHandoff.Complete x s a .immediate scan h k ∧
      z = .durable ⟨SweepHandoff.attach a h k, u⟩ ps p ∧
      DurableImage.Applied (SweepHandoff.attach a h k) x ps p (i.attach u.post) u ∧
      PostImage.Applied ps p.post i.post u.post
  | .cancel i a why q => ∃ u, z = .cancel (a.attach u) (CancelImage.input why q) ∧
    CancelImage.Applied i x.db.leak x.db.repair why q a.order u

def Law :=
  ∀ f x s y t op, LiveDriver.Ready f x s → Admitted f x s y t op →
    ∃ z, LiveDriver.input x z = input x op ∧ Linked f x s y t z op ∧
      LiveDriver.Invoke f x s y t z ∧ LiveDriver.Checked f ⟨x, s, z, y, t⟩

end MVCC.ReturningCall
