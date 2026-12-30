-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonImage
import ProcessImage
import WorkImage
import SweepRecords

namespace MVCC.SweepImage
open Reclaim Isolation Driver Driver.Loops

structure Tables where
  input : QueueIndex.Input
  data : List Row
  system : List Row

structure Calls (T C W A : Type) where
  limit : HorizonImage.Query T
  process : Option (ProcessImage.Calls C W A)
  marks : List (WorkImage.Call T)

abbrev Sample := Calls (ReplayDevice.Tracked HorizonDevice.State)
  (ReplayDevice.Tracked (QueueDevice.Machine QueueDevice.Log))
  (ReplayDevice.Tracked ClaimDevice.State)
  (ReplayDevice.Tracked (QueueDevice.Machine ProcessDevice.State))

variable {M T C W A : Type}

def Tables.Loaded (a : Tables) (x : World M) (m : Durability) :=
  QueueIndex.Loaded x m a.input a.data a.system

def Started (x : World M) (s : ServiceOps.State) (a : Tables) :
    Durability → Option (ProcessImage.Calls C W A) → Prop
  | .deferred, some i => ProcessImage.Started s.pending (SweepRecords.lo x)
      (SweepRecords.hi x .deferred) a.data i
  | .immediate, none => True
  | _, _ => False

structure Entered (x : World M) (m : Durability) (s : ServiceOps.State)
    (stop : Option Nat) (a : Tables) (i : Calls T C W A) : Prop where
  limit : HorizonImage.Entered x.window (SweepRecords.phase x m) i.limit
  data : Started x s a m i.process
  marks : ∀ d u, SweepPlan.both x.window x.db.clock m a.data a.system = some (d, u) →
    WorkImage.Entered (WorkImage.batches m (d.ids ++ u.ids) stop) i.marks

def Callback (x : World M) (s : ServiceOps.State) (a : Tables) :
    Durability → Option (ProcessImage.Calls C W A) → Option ProcessFrames.Stack → Prop
  | .deferred, some i, some t => ProcessImage.Applied s.pending (SweepRecords.lo x)
      (SweepRecords.hi x .deferred) a.data i t
  | .immediate, none, none => True
  | _, _, _ => False

def Tables.stack (a : Tables) (limit : HorizonFrames.Stack) (p : Option ProcessFrames.Stack) :
    SweepRecords.Stack := ⟨a.input, a.data, a.system, limit, p⟩

-- The fallible table service reports the completed prefix. Derive
-- the scan fields of any flush, leaving other service results intact.
-- In particular, a partial system scan still includes all deferred
-- data callbacks. Its tracker has seen no removals.
structure Applied (x : World M) (m : Durability) (s : ServiceOps.State)
    (stop : Option Nat) (a : Tables) (i : Calls T C W A) (d u : Batch)
    (out : SweepPlan.Output) (h : HorizonFrames.Stack) (p : Option ProcessFrames.Stack) :
    Prop where
  limit : HorizonImage.Applied x.window (SweepRecords.phase x m) i.limit h
  data : Callback x s a m i.process p
  marks : WorkImage.Applied m d u stop i.marks
  trace : NativeSweep.Trace x m stop a.input s.pending a.data a.system d u out
  effects : SweepPlan.Applied x m (NativeSweep.before m d u stop) out
  result : ∀ raw, let b := NativeSweep.supply raw a.system d u stop out
    SweepRecords.Bound x m s stop b (a.stack h p) ∧
    SweepRecords.Seen x m s stop b (a.stack h p) ∧
    b.processed = WorkImage.removed i.marks ∧
    (stop = none → Executed x m b ∧ NativeSweep.Eligible x m b) ∧
    ∀ e : ReturnCode.Early, e.mode = m →
      (match stage e with
       | .skipped => False
       | .failed => stop ≠ none
       | .finished => stop = none) →
      Stopped x e b ∧ NativeSweep.Eligible x m b

def Law :=
  ∀ M (x : World M) m (s : ServiceOps.State) stop (a : Tables),
    a.Loaded x m → Unpersisted.Matches x.window.durable x.disk s.pending →
    (∃ i : Sample, Entered x m s stop a i) ∧
    ∀ T C W A (i : Calls T C W A), Entered x m s stop a i →
      ∃ d u out h p, Applied x m s stop a i d u out h p

end MVCC.SweepImage
