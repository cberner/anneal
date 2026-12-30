-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushCalls
import ReleaseScan
import DurableCalls
import DurableRows

namespace MVCC.DurableLive
open Reclaim Isolation PublicMap DurableCalls
open GuardOps (State)

structure Input where
  flush : FlushCalls.Input
  stack : Stack

def streams (a : FlushCalls.Input) : DurableTurns.Batch :=
  ⟨a.sweep.source.memory, a.batch.queues.direct⟩

def Input.queue (a : Input) := streams a.flush

def Input.transfer (a : Input) (x : State) :=
  DurableRows.Bound (a.flush.world x) a.flush.sweep.source a.flush.sweep.data

def Input.repair (a : Input) (x : State) :=
  ReturnCode.policy a.flush.batch.quick x.db.repair

def primary (a : FlushCalls.Input) (x : State) :=
  Driver.primary (a.world x) a.prepared a.batch

def Input.event (a : Input) (p : Path) : Driver.Input Rows :=
  .commit a.flush.offered a.flush.batch.quick p.request

-- At the call to commit the system queues are closed. A successful
-- disk write transfers all allocated pages, settles pending pins and
-- drains the system pages before the epilogue can inspect its table.
inductive Effects (f : File) (x : State) (a : FlushCalls.Input) :
    List Nat → Path → State → ServiceOps.State → Prop where
  | disk (e : PublishRun.Fault) :
    Effects f x a [] (.disk e)
      (discardAfter (a.world x) a.offered (.before .immediate)
        a.batch.finalWork.disk a.batch.processed) a.closed
  | write {mid ps sweep y out} (cfg : Outcome.Policy)
      (drain : DirectDrain.Return (a.world x) a.prepared (.normal .immediate)
        a.batch false a.closed a.tracked mid)
      (room : fits (fresh (primary a x).db))
      (scan : ReleaseScan.Service (api f) (primary a x) mid
        (Cutoff.purge (a.world x).tracker.saves) ps sweep y out) :
    Effects f x a ps (.write cfg sweep) y out

-- The service runs on the same flush, independent of any choice
-- of stack for its returning caller.
abbrev Service (f : File) (x : State) (a : Input) := Effects f x a.flush

-- Use one release prefix for the memory service and callback log,
-- including on a partial scan. No End, invalidation or history
-- transition is supplied by a client.
structure Legal (f : File) (x : State) (s : ServiceOps.State)
    (a : Input) (y : State) (out : ServiceOps.State) : Prop where
  user : a.flush.User f x s
  system : a.flush.SystemBatch f x s .immediate
  pending : a.transfer x
  calls : ∃ ps p, Service f x a ps p y out ∧
    Bound a.queue (a.repair x) x.restoredId.isSome ps p a.stack

structure Derived (f : File) (x : State) (s : ServiceOps.State)
    (a : Input) (y : State) (out : ServiceOps.State) (ps : List Nat) (p : Path) : Prop where
  records : Seen a.queue (a.repair x) x.restoredId.isSome ps p a.stack
  released : ReleaseScan.releases a.stack.post = ps
  cutoff : FlushCalls.Cutoff x a.flush .immediate a.stack.submit
  scanned : a.flush.Seen x s .immediate
  transferred : QueueIndex.Matches (a.flush.world x) .deferred .data
    (DurableRows.vectors a.queue.pending)
  memory : Frames a.stack x.db.header a.flush.offered y.db.header
    (WriterNative.marks p.request.expected)
  invalid : y.db.invalid = (x.db.invalid || SubmitCalls.invalidated a.stack.submit)
  step : PublicDriver.Invoke f x s (a.event p) y out
  report : PublicDriver.Local f x (a.event p) y
  replay : ∀ c, PublicDriver.Replay f x s [a.event p] y out c c

def Law :=
  ∀ f x s a y out, PublicDriver.Ready f x s → DraftPages.Tracked f x →
    Legal f x s a y out →
    ∃ ps p, Service f x a ps p y out ∧ Derived f x s a y out ps p ∧
      ∀ qs q, Service f x a qs q y out →
        Bound a.queue (a.repair x) x.restoredId.isSome qs q a.stack →
        qs = ps ∧ q.io = p.io ∧ q.failed = p.failed ∧ q.error = p.error

end MVCC.DurableLive
