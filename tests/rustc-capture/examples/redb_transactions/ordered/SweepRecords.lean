-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonFrames
import ProcessFrames
import NativePrepare

namespace MVCC.SweepRecords
open Reclaim Isolation Driver Loops SweepPlan HorizonFrames

variable {M : Type}

def phase (x : World M) (m : Durability) := (Pass.normal m).phase x.db.clock
def hi (x : World M) (m : Durability) := ceiling x.window (phase x m)
def lo (x : World M) := (work x.window).head?.getD (hi x .deferred)
def rows (x : World M) (data : List Row) :=
  ProcessLines.selected (lo x) (hi x .deferred) data

structure Stack where
  source : QueueIndex.Input
  data : List Row
  system : List Row
  cutoff : HorizonFrames.Stack
  callback : Option ProcessFrames.Stack

def Call (x : World M) (s : Unpersisted.State) (data : List Row) :
    Durability → Option ProcessFrames.Stack → Prop
  | .deferred, some a => ProcessFrames.Bound s (lo x) (hi x .deferred) (rows x data) a
  | .immediate, none => True
  | _, _ => False

def Checked (x : World M) (s : Unpersisted.State) (data : List Row) :
    Durability → Option ProcessFrames.Stack → Prop
  | .deferred, some a => ProcessFrames.Seen s (lo x) (hi x .deferred) (rows x data) a
  | .immediate, none => True
  | _, _ => False

def entries (x : World M) (data : List Row) : Durability → Option Batch
  | .deferred => some (ProcessLines.batch (rows x data))
  | .immediate => plan x.window .immediate .data data (hi x .immediate) none data

def batches (x : World M) (m : Durability) (a : Stack) :=
  (entries x a.data m).bind fun d =>
    (plan x.window m .system a.system (hi x m) none a.system).map fun u => (d, u)

def systemJobs (u : Batch) : Option Nat → Jobs
  | none => tag .system u
  | some n => (tag .system u).take n

-- Deferred data filtering is infallible in this interface. Even an
-- interrupted system pass starts in the state left by the last data
-- callback. Immediate passes count both tables toward the cutoff.
def execute (x : World M) (s : Unpersisted.State) (data : List Row)
    (d u : Batch) (stop : Option Nat) : Durability → Option Output
  | .deferred =>
    let t := ProcessLines.result s (rows x data)
    (perform .deferred t.state (systemJobs u stop)).map (ProcessLines.append t)
  | .immediate => perform .immediate s (NativeSweep.before .immediate d u stop)

structure Bound (x : World M) (m : Durability) (s : ServiceOps.State)
    (stop : Option Nat) (b : Flush) (a : Stack) : Prop where
  read : QueueIndex.Loaded x m a.source a.data a.system
  limit : HorizonFrames.Bound x.window (phase x m) a.cutoff
  process : Call x s.pending a.data m a.callback
  complete : ∃ d u out, batches x m a = some (d, u) ∧
    execute x s.pending a.data d u stop m = some out ∧
    b = NativeSweep.supply b a.system d u stop out

structure Seen (x : World M) (m : Durability) (s : ServiceOps.State)
    (stop : Option Nat) (b : Flush) (a : Stack) : Prop where
  limit : HorizonFrames.Seen x.window (phase x m) a.cutoff
  process : Checked x s.pending a.data m a.callback
  scheduled : ∃ d u out, both x.window x.db.clock m a.data a.system = some (d, u) ∧
    perform m s.pending (NativeSweep.before m d u stop) = some out ∧
    b = NativeSweep.supply b a.system d u stop out
  supplied : NativePrepare.Scanned x m s stop b

def Interrupted (x : World M) (s : ServiceOps.State) (e : ReturnCode.Early) (b : Flush) :=
  match Loops.stage e with
  | .skipped => b.extracted = [] ∧ b.processed = []
  | .failed => ∃ n a, Bound x e.mode s (some n) b a
  | .finished => ∃ a, Bound x e.mode s none b a

def Law :=
  ∀ M (x : World M) s b,
    (∀ m stop, (NativePrepare.Scanned x m s stop b ↔ ∃ a, Bound x m s stop b a) ∧
      ∀ a, Bound x m s stop b a → Seen x m s stop b a) ∧
    ∀ e, Interrupted x s e b ↔ NativePrepare.Interrupted x s e b

end MVCC.SweepRecords
