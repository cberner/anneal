-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PinRun
import GuardOps
import Exit

namespace MVCC.PinLive
open PublicMap GuardOps Isolation ReturnCode Reclaim TypedCalls
open MirEvidencePublishMir

-- Registration happens after the worker's sweep of older entries.
-- Count other readers and savepoints separately from the one
-- reference for each already-pending transaction.
def readers (x : State) (id : Nat) :=
  x.db.readers.count id + LivePins.saved id false x.tracker.saves.live

def active (x : State) := (readers x x.window.durable) + (physical x).pending.length
def persistent (x : State) := (others x).persistent x.window.durable

def tracker (x : State) (work : List Nat) :=
  WriterPins.initial x.window.durable (physical x).pending work
    (readers x x.window.durable) (persistent x)

def remaining (x : State) (b : Flush) :=
  x.tracker.work.filter fun id => !(b.processed.contains id)

def post (x : State) (w : Draft Rows) (b : Flush) (p : Pin) :=
  complete x (.normal .deferred) b p.failed (install x w (.normal .deferred) b p.failed)

structure Ready (x : State) : Prop where
  valid : x.db.invalid = false
  tracked : Pending x.window.durable x.now x.tracker.pending
  before : x.window.durable ≤ x.now
  next : x.now < x.db.clock
  unchanged : allowed x .deferred

-- These effects are over the physical map. The safety journal also
-- retains the failed id when a visible publication invalidates the
-- writer. A service error at addRef is only reachable on a first pin.
structure Seen (x y : State) (b : Flush) (p : Pin) (t : Call) : Prop where
  observed : (PinRun.register b.more p).Seen t
  log : MirView.trace body_register (WriterPins.choices b.more p) = some t.events
  checked : PinRun.Returned b.more (active x) (persistent x) p t ↔
    PinRun.Fits (active x) (persistent x) p
  fresh : x.db.clock ∉ (physical x).pending
  anchor : y.window.durable = x.window.durable
  pending : (physical y).pending = if p.failed then (physical x).pending
    else x.db.clock :: (physical x).pending
  work : y.tracker.work = if b.more && !p.failed then x.db.clock :: remaining x b
    else remaining x b
  applied : WriterPins.register x.window.durable x.db.clock (persistent x)
      (tracker x (remaining x b)) b.more p = some (tracker y y.tracker.work, p.failed)
  refs : ∀ id, ReaderCounts.total y.db.readers (others y) id =
      ReaderCounts.total x.db.readers (others x) id +
        if id = x.window.durable ∧ p.failed = false then 1 else 0

def Law :=
  ∀ x w b p t, Ready x → Uses body_register (WriterPins.choices (Flush.more b) p) t →
    Seen x (post x w b p) b p t

end MVCC.PinLive
