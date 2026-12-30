-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredCalls
import BarrierRun
import PinLive
import FlushCalls

namespace MVCC.DeferredLive
open Reclaim Isolation PublicMap Outcome DeferredCalls
open GuardOps (State)

structure Input where
  flush : FlushCalls.Input
  quick : Bool
  stack : Stack

-- The two streams have different observation points in the worker.
-- Both are computed from the journal that DirectDrain consumes.
def streams (a : FlushCalls.Input) (x : State) : DeferredTurns.Batch :=
  let b := a.batch
  let z := a.world x
  let test := DeferredQueue.test z.window.durable (b.plan z (.normal .deferred)) b.finalWork.disk
  ⟨b.deferred.initial.filter test, b.deferred.callbacks.filter test⟩

def Input.queue (a : Input) (x : State) := streams a.flush x

def settle (a : FlushCalls.Input) (x : State) (out : ServiceOps.State) (r : Deferred) :=
  let drain := NativeDispatch.Register (a.world x) a.prepared a.batch a.closed a.tracked
  match r with
  | .io => out = a.closed
  | .lookup => drain true out
  | .register p => drain p.failed out

def Input.handoff (a : Input) (x : State) (out : ServiceOps.State) :=
  match decode a.stack with
  | none => False
  | some r => settle a.flush x out r

-- Only local data, queue, memory and tracker calls are inputs. Decode
-- the handoff from the same logs as the final memory and caller states.
structure Legal (f : File) (x : State) (s : ServiceOps.State)
    (a : Input) (out : ServiceOps.State) : Prop where
  user : a.flush.User f x s
  mode : allowed x .deferred
  system : a.flush.SystemBatch f x s .deferred
  execution : Accepted (a.queue x) a.quick x.restoredId.isSome a.flush.batch.stored a.stack
  drain : a.handoff x out

def finish (a : FlushCalls.Input) (x : State) (r : Deferred) :=
  let closed := x.flushed a.writer a.root a.work
  match r with
  | .io => discardAfter closed a.offered (.before .deferred)
      a.batch.finalWork.disk a.batch.processed
  | .lookup => install closed a.prepared (.normal .deferred) a.batch true
  | .register pin => complete closed (.normal .deferred) a.batch pin.failed
      (install closed a.prepared (.normal .deferred) a.batch pin.failed)

def Input.world (a : Input) (x : State) (r : Deferred) := finish a.flush x r

def Input.request (a : Input) (r : Deferred) := Request.barrier a.flush.batch.stored r
def Input.event (a : Input) (r : Deferred) : Driver.Input Rows :=
  .commit a.flush.offered a.quick (a.request r)

def Effect (a : Input) (x : State) (r : Deferred) :=
  let h := x.db.header
  let v := a.flush.offered.version
  let y := a.world x r
  TypedCalls.Effect a.stack.barrier WriterMemory.relevant (WriterMemory.step v)
    (WriterMemory.initialState h) (fun z =>
      z.guard = .idle ∧ z.exposed = y.db.header ∧
      z.releases = WriterNative.marks (a.request r).expected)

-- The allocator and the non-durable worker must see the same two
-- streams. First extract from the queue at the initial root flush.
-- Only the later callback stream may contain subsequent retirements.
structure Extraction (f : File) (x : State) (s : ServiceOps.State) (a : Input) : Prop where
  split : SystemSplit.Seen (api f).config
    (prepare (a.flush.world x) a.flush.prepared (api f) (.normal .deferred)
      a.flush.batch.present) a.flush.work (NativePrepare.shut a.flush.alloc s)
    a.flush.batch.finalWork a.flush.closed a.flush.batch.extracted
    a.flush.batch.deferred.initial
  all : a.flush.closed.alloc.metadata =
    a.flush.batch.deferred.initial ++ a.flush.batch.deferred.added
  initial : (a.queue x).initial =
    a.flush.batch.deferred.initial.filter a.flush.closed.pending.pages
  added : (a.queue x).added =
    a.flush.batch.deferred.callbacks.filter a.flush.closed.pending.pages

-- No tracker call can be paired with a failed barrier or id read.
-- Otherwise check the effects of the recorded registration on the
-- live reader counts, pending ancestors and pending work.
def RegistrationAt (a : Input) (x : State) : Deferred → Prop
  | .io | .lookup => a.stack.pin = none
  | .register p => ∃ t, a.stack.pin = some t ∧
    PinLive.Seen x (a.world x (.register p)) a.flush.batch p t

-- The caller and the service can both return an error. The release
-- sequence in the native frame determines whether the header changed.
structure Derived (f : File) (x : State) (s : ServiceOps.State)
    (a : Input) (out : ServiceOps.State) (r : Deferred) : Prop where
  calls : Seen (a.queue x) a.quick x.restoredId.isSome a.flush.batch.stored a.stack r
  registered : RegistrationAt a x r
  splitAt : FlushCalls.Cutoff x a.flush .deferred a.stack.submit
  scanned : a.flush.Seen x s .deferred
  extraction : Extraction f x s a
  freed : DirectDrain.vector (a.flush.world x) (.normal .deferred) a.flush.batch
    (branch r).failed = if (branch r).failed then [] else (a.queue x).pages
  memory : Effect a x r
  barrier : BarrierRun.Seen x.db.header a.flush.offered.version (io r) a.stack.barrier
  error : (a.world x r).db.invalid = (x.db.invalid || (branch r).failed)
  step : PublicDriver.Invoke f x s (a.event r) (a.world x r) out
  report : PublicDriver.Local f x (a.event r) (a.world x r)
  replay : ∀ c, PublicDriver.Replay f x s [a.event r] (a.world x r) out c c

def Law :=
  ∀ f x s a out, PublicDriver.Ready f x s → DraftPages.Tracked f x → Legal f x s a out →
    ∃ r, Derived f x s a out r ∧
      ∀ other, DeferredCalls.Bound (a.queue x) a.quick x.restoredId.isSome
        a.flush.batch.stored a.stack other →
        other = r

end MVCC.DeferredLive
