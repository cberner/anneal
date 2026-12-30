-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CancelRun
import PublicDriver

namespace MVCC.CancelLive
open Reclaim Isolation PublicMap
open GuardOps (State)

-- apply_on_abort takes the created-persistent set in ascending
-- savepoint order. The tracker holds live entries newest first.
-- A staged deletion of an older persistent entry must survive.
def created (s : Saves Rows) : WriterAbort.Created :=
  ((s.live.filter fun p => !s.kept false p).map fun p => (p.name, p.snap.id)).reverse

def Released (x y : State) :=
  let s := x.tracker.saves
  (created s).Pairwise (fun a b => a.1 < b.1) ∧
  (∀ key, key ∈ created s ↔
    ∃ p, p ∈ s.live ∧ p.persistent = true ∧ p.name ∈ s.created ∧ (p.name, p.snap.id) = key) ∧
  ∀ p, p ∈ y.tracker.saves.live ↔ p ∈ s.live ∧ (p.persistent = false ∨ p.name ∉ s.created)

structure Input where
  writer : Draft Rows
  work : Work
  alloc : MemoryOps.State
  order : List Nat
  stack : CancelCalls.Stack

def Input.draft (a : Input) := { a.writer with allocated := a.work.ledger.members }
def Input.event (a : Input) (r : Cancellation.Input) : Driver.Input Rows := .cancel a.draft r
def Input.endAt (a : Input) (x : State) (r : Cancellation.Input) :=
  Driver.rolled x a.writer a.work r

-- Order is the iterator's actual sequence, independent of the order
-- of allocation. The user may have changed the private ledger in
-- a partially completed operation, before deciding to roll back.
structure Legal (f : File) (x : State) (s : ServiceOps.State) (a : Input)
    (r : Cancellation.Input) (t : MemoryOps.State) : Prop where
  live : x.active a.writer
  before : MemoryOps.Run (api f).config x.work s.alloc a.work a.alloc
  unwind : RollbackOps.Unwind a.work a.alloc r a.order t
  records : CancelCalls.Bound x.db.leak x.db.repair a.order r a.stack

def Returned (x y : State) (a : Input) (r : Cancellation.Input) :=
  let result := WriterAbort.after x.db.repair (created x.tracker.saves) a.order r
  y.db.header = x.db.header ∧ y.db.invalid = x.db.invalid ∧ y.db.repair = result.repair ∧
  result.closed = true ∧ result.retired = created x.tracker.saves ∧
  result.freed.Perm (if r.io then [] else a.work.ledger.members) ∧
  (r.io = true → y.disk = a.work.disk) ∧
  ∀ p, p ∈ result.freed → y.store p = none

structure Derived (f : File) (x : State) (s : ServiceOps.State) (a : Input)
    (r : Cancellation.Input) (t : MemoryOps.State) : Prop where
  seen : CancelCalls.Seen x.db.leak x.db.repair a.order r a.stack
  executed : CancelRun.Completed x.db.leak x.db.repair a.order r a.stack
  order : a.order.Perm a.work.ledger.members
  space : RollbackOps.Space r (undo a.work a.order).disk a.alloc a.order t
  saves : Released x (a.endAt x r)
  result : Returned x (a.endAt x r) a r
  step : PublicDriver.Invoke f x s (a.event r) (a.endAt x r) { s with alloc := t }
  report : PublicDriver.Local f x (a.event r) (a.endAt x r)
  replay : ∀ c,
    PublicDriver.Replay f x s [a.event r] (a.endAt x r) { s with alloc := t } c c

def Submitted (f : File) (x : State) (s : ServiceOps.State) (w : Draft Rows)
    (r : Cancellation.Input) (y : State) (out : ServiceOps.State) :=
  ∃ a t, Legal f x s a r t ∧ w = a.draft ∧ y = a.endAt x r ∧ out = { s with alloc := t }

def Law :=
  (∀ f x s a r t, PublicDriver.Ready f x s → Legal f x s a r t → Derived f x s a r t) ∧
  ∀ f x s w r y out,
    NativeDispatch.Cancel (api f) x s w r y out ↔ Submitted f x s w r y out

end MVCC.CancelLive
