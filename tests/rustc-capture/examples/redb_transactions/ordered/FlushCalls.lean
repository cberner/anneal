-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushPages
import SubmitCalls

namespace MVCC.FlushCalls
open Reclaim Isolation PublicMap
open GuardOps (State)

-- The user and system parts of the flush share the staging ledger.
-- Its closing system root and private extents become the offer.
structure Input where
  writer : Draft Rows
  root : Root
  binding : Option Root
  work : Work
  alloc : MemoryOps.State
  tracked : List Nat
  index : FlushPages.Index
  service : Flush
  closed : ServiceOps.State
  sweep : SweepRecords.Stack

def Input.prepared (a : Input) := Writers.finishData a.writer a.root a.work.ledger.members
def Input.batch (a : Input) := a.index.label a.service
def Input.offered (a : Input) := a.batch.close a.prepared
def Input.world (a : Input) (x : State) := x.flushed a.writer a.root a.work

def Input.User (a : Input) (f : File) (x : State) (s : ServiceOps.State) :=
  WriteDirectory.Call f x a.writer s a.root a.binding a.work a.alloc a.tracked

def Input.SystemBatch (a : Input) (f : File) (x : State) (s : ServiceOps.State) (mode : Durability) :=
  FlushPages.Batch f (a.world x) a.prepared (NativePrepare.shut a.alloc s)
    (a.binding.getD none) mode a.index a.service a.closed a.sweep

def Input.Seen (a : Input) (x : State) (s : ServiceOps.State) (mode : Durability) :=
  SweepRecords.Seen (a.world x) mode (NativePrepare.shut a.alloc s) none a.batch a.sweep

def Input.Full (a : Input) (f : File) (x : State) (s : ServiceOps.State) (mode : Durability) :=
  NativeDispatch.Full (api f) (a.world x) a.prepared (NativePrepare.shut a.alloc s)
    mode a.batch a.closed

-- The cutoff for queued data comes from the same field passed to
-- drop_unpersisted_data_freed_after. The durable table retains its
-- page keys. The deferred table contains only newer transaction ids.
def Cutoff (x : State) (a : Input) (m : Durability) (stack : SubmitCalls.Stack) :=
  SubmitCalls.purge x.restoredId stack = some x.restoredId ∧
  x.restoredId.getD x.now = x.source.id ∧
  ∀ raw data system, QueueIndex.Loaded (a.world x) m raw data system →
    ∀ p k, QueueIndex.retired a.work.disk .data p = some k →
      QueueIndex.locations data p =
        if x.restoredId.getD x.now < k.id then []
        else match m with
          | .immediate => [k]
          | .deferred => if x.window.durable < k.id then [⟨k.id, 0⟩] else []

def Law :=
  ∀ f x s (a : Input) m quick failed stack,
    PublicDriver.Ready f x s → DraftPages.Tracked f x → a.User f x s → a.SystemBatch f x s m →
    SubmitCalls.Bound quick x.restoredId.isSome (.worker m failed) stack →
      a.Full f x s m ∧ Cutoff x a m stack ∧
      a.Seen x s m ∧ QueueIndex.Loaded (a.world x) m a.sweep.source a.sweep.data a.sweep.system

end MVCC.FlushCalls
