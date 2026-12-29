-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueStore
import ServiceOps

namespace MVCC.QueueJournal
open Reclaim Isolation QueueStore

-- M3 reports pages retired from the two source trees. Restoration
-- additionally returns the data allocations above the selected id.
-- This input has no cutoff, queue partition, work flag or direct drain.
structure Data where
  retired : List Nat
  restored : List Nat

def Data.vector (t : Data) := t.restored ++ t.retired

structure Source (now : Nat) (u : Plan) (d : Disk) (t : Data)
    (system : List Nat) : Prop where
  unique : QueueIndex.unique (t.vector ++ system) = true
  record : ∀ p, u.released p = (t.retired ++ system).contains p
  user : ∀ p, p ∈ t.retired → ∃ a, d.journal p = some a ∧ a.spans .data u.base
  admin : ∀ p, p ∈ system →
    (∃ a, d.journal p = some a ∧ a.spans .system now) ∨
      (u.post = false ∧ u.owner p = .system ∧ ∃ a, u.adopted p = some a)
  reset : ∀ p, p ∈ t.restored ↔ u.base < now ∧
    ∃ a, d.journal p = some a ∧ a.family = .data ∧ u.base < a.born

def LedgerOf (u : Plan) (d : Disk) :=
  ∀ p a, u.adopted p = some a → d.journal p = none ∧ a.family = .system

def Accounted (now : Nat) (u : Plan) (d : Disk) (t : Data) (system : List Nat) :=
  (∀ p, u.released p = true → u.retires now d p) ∧
    (∀ p, p ∈ t.vector ↔ DataRow u now d p) ∧
    system.Nodup ∧ ∀ p, p ∈ system ↔ SystemRow u d p

-- A successful store reports whether at least one page was pushed,
-- independently of how many pagination keys were reserved.
def flags (t : Data) (rows : Chunks) : Outcome.Stored :=
  ⟨!t.vector.isEmpty, !rows.flatten.isEmpty⟩

variable {M : Type}

def dataOf (s : MemoryOps.State) : Data := ⟨s.deferred, s.restored⟩

def Recorded (b : Flush) (s : MemoryOps.State) :=
  ∀ p, b.released p = (s.deferred ++ s.metadata).contains p

-- Check the same release map against the vector after *all* system
-- operations. Durable and epilogue stores pass None for diversion.
-- The epilogue never produces a new user retirement.
inductive Sent (x : World M) (b : Flush) (s : ServiceOps.State) : Pass → Prop where
  | durable (r : Durable) (rows : Chunks)
      (system : r.queued x.db.repair = s.alloc.metadata)
      (log : Source x.now (b.plan x (.normal .immediate)) b.finalWork.disk
        (dataOf s.alloc) (r.queued x.db.repair))
      (data : write 400 (dataOf s.alloc).vector (rows.map (fun _ => [])) = some rows)
      (sent : r.run x.db.repair = some b.queues) :
      Sent x b s (.normal .immediate)
  | deferred (r : Feed) (rows : Chunks)
      (system : r.input = s.alloc.metadata)
      (log : Source x.now (b.plan x (.normal .deferred)) b.finalWork.disk
        (dataOf s.alloc) r.input)
      (sent : defer r s.pending = some (b.deferred, rows))
      (reported : b.stored = flags (dataOf s.alloc) rows) :
      Sent x b s (.normal .deferred)
  | after (purge : Nat) (r : Feed) (rows : Chunks)
      (data : dataOf s.alloc = ⟨[], []⟩) (system : r.input = s.alloc.metadata)
      (log : Source x.now (b.plan x (.epilogue purge)) b.finalWork.disk ⟨[], []⟩ r.input)
      (sent : r.store = some rows)
      (reported : b.stored = flags ⟨[], []⟩ rows) :
      Sent x b s (.epilogue purge)

def Delivery (x : World M) (pass : Pass) (b : Flush) :=
  (∀ p, b.released p = true → (b.plan x pass).retires x.now b.finalWork.disk p) ∧
  (pass.mode = .immediate →
    Handoff b.queues (b.plan x pass) b.finalWork.disk) ∧
  (pass = .normal .deferred →
    DeferredQueue.Source b.deferred x.window.durable (b.plan x pass) b.finalWork.disk) ∧
  Hints x pass b

def Law :=
  (∀ now u d t system, Source now u d t system → LedgerOf u d →
    Accounted now u d t system) ∧
  ∀ M (x : World M) pass b s, Sent x b s pass →
    LedgerOf (b.plan x pass) b.finalWork.disk →
    (pass = .normal .deferred → ∀ p, b.finalWork.adopted p = none) →
    Unpersisted.Matches x.window.durable b.finalWork.disk s.pending →
    Recorded b s.alloc ∧ Delivery x pass b

end MVCC.QueueJournal
