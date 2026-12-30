-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrackingFrames
import ShardFrames
import RetireFrames

namespace MVCC.PoolFrames
open TypedCalls ReaderFrames MirEvidenceAllocationMir
open MemoryOps (State)
open PageTracking (Policy update)

-- A successful allocation can come from the normal policy, the
-- lowest-page policy, or the dedicated compaction probe. The memory
-- helper has one retry after growing the file.
inductive Method where
  | policy (low : Bool)
  | lowest

def Method.entry : Method → MirView.Body
  | .policy _ => body_allocate
  | .lowest => body_lowest

def Method.outer : Method → List Nat
  | .policy b => [Slots.bit b, 0]
  | .lowest => [0]

def Method.worker : Method → MirView.Body
  | .policy false => MirEvidenceBuddyMir.body_allocate
  | _ => MirEvidenceBuddyMir.body_lowest

def path (grow : Bool) :=
  if grow then [0, 0, 0, 0, 0, 0] else [0, 1, 0, 0]

structure Issue where
  method : Method
  grow : Bool
  entry : Call
  worker : Call
  helper : Call
  track : TrackingFrames.Stack
  record : Call

structure Release where
  worker : Call
  helper : Call
  track : TrackingFrames.Stack

structure Reserve (x : State) (data : Bool) (p : Nat) (a : Issue) : Prop where
  entry : Uses a.method.entry a.method.outer a.entry
  worker : Uses a.method.worker [0] a.worker
  helper : Uses MirEvidenceBuddyMir.body_allocateHelper (path a.grow) a.helper
  track : TrackingFrames.Bound (TrackingFrames.selected data x.user) true a.track
  record : Uses MirEvidenceOwnershipMir.body_record (ShardFrames.add x.privateSet p) a.record

structure Recycle (x : State) (data : Bool) (a : Release) : Prop where
  worker : Uses MirEvidenceBuddyMir.body_release [] a.worker
  helper : Uses MirEvidenceBuddyMir.body_releaseHelper [] a.helper
  untrack : TrackingFrames.Bound (TrackingFrames.selected data x.user) false a.track

def Issue.result (a : Issue) (x : State) (data : Bool) (p : Nat) :=
  TrackingFrames.returned data p x.user a.track

def Release.result (a : Release) (x : State) (data : Bool) (p : Nat) :=
  TrackingFrames.returned data p x.user a.track

-- Caller and worker return the same allocation. Record the page
-- after the successful page tracker call. The ledger is authoritative
-- even when compaction has disabled the independent tracker.
structure Issued (x : State) (data : Bool) (p : Nat) (a : Issue) : Prop where
  entry : MirView.trace a.method.entry a.method.outer = some a.entry.events
  worker : MirView.trace a.method.worker [0] = some a.worker.events
  helper : MirView.trace MirEvidenceBuddyMir.body_allocateHelper (path a.grow) = some a.helper.events
  track : TrackingFrames.Seen data true p x.user a.track
  result : a.result x data p = update data true p x.user
  recorded : Shards.has x.privateSet p = false →
    Completed a.record (ShardFrames.record p) x.privateSet (Shards.insert x.privateSet p)

structure Recycled (x : State) (data : Bool) (p : Nat) (a : Release) : Prop where
  worker : MirView.trace MirEvidenceBuddyMir.body_release [] = some a.worker.events
  helper : MirView.trace MirEvidenceBuddyMir.body_releaseHelper [] = some a.helper.events
  untrack : TrackingFrames.Seen data false p x.user a.track
  result : a.result x data p = update data false p x.user

def Law :=
  ∀ x data p,
    (∀ a, Reserve x data p a → Issued x data p a) ∧
    (∀ a, Recycle x data a → Recycled x data p a) ∧
    (∀ y method grow, update data true p x.user = some y →
      ∃ a, Reserve x data p a ∧ a.method = method ∧ a.grow = grow ∧ a.result x data p = some y) ∧
    ∀ y, update data false p x.user = some y ↔
      ∃ a, Recycle x data a ∧ a.result x data p = some y

end MVCC.PoolFrames
