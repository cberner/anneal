-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueJournal
import Exit

namespace MVCC.NativePrepare
open Reclaim Isolation ServiceOps

variable {M : Type}

-- At entry to flush_and_close all private pages belong to this
-- writer. The adoption map is populated only in the durable tail.
structure Linked (a : Api M) (x : World M) (s : State) : Prop where
  aligned : Aligned a.config x.window.durable x.work s
  current : Current x.work s
  privateOnly : ∀ p, x.work.adopted p = none

-- The directory service returns the resolved table, its final bytes
-- and the calls on the private allocator. Independently check the
-- closed tracker returned alongside the directory.
structure Directory (a : Api M) (x : World M) (w : Draft M) (s : State)
    (root : Root) (binding : Option Root) (j : Work) (t : MemoryOps.State)
    (recorded : List Nat) : Prop where
  live : x.active w
  closed : x.db.leak ≠ .openTable
  ops : MemoryOps.Run a.config x.work s.alloc j t
  tracked : ∃ set, PageTracking.close t.user = some (set, .closed) ∧ recorded.Perm set
  same : match w.pending with
    | none => a.resolve x.store w.version.user.root = binding
    | some staged => ∃ r, binding = some r ∧ stamp staged = stamp r
  found : a.resolve j.disk.arena.store root = binding
  tree : a.tableTree j.disk.arena.store (binding.getD none) w.version.user.data

def shut (t : MemoryOps.State) (s : State) : State :=
  ⟨{ t with user := .closed }, s.pending⟩

-- These are tree-service obligations. The M3 user result is fixed
-- before any system work, the system root only after it. A page
-- retained by both the current and the new tree must have identical
-- ancestry. Retirement, eligibility and handoff are derived separately.
structure Trees (a : Api M) (x : World M) (w : Draft M) (pass : Pass)
    (b : Flush) : Prop where
  data : ∀ p, Reach a.config.links x.store (seed w.version.user.root) p →
    (p ∈ x.work.ledger.members ∧ b.owner p = .data ∧ b.released p = false) ∨
      (b.released p = false ∧ Reach a.config.links x.store (seed x.source.root) p)
  system : Lineage a.config.links x.now (b.plan x pass) b.finalWork.disk
    b.finalWork.ledger (systemView (b.close w).version)
  onlySystem : pass.post = true → ∀ p, p ∈ b.finalWork.ledger.members →
    b.owner p = .system

def Operations (a : Api M) (x : World M) (w : Draft M) (pass : Pass)
    (b : Flush) (s t : State) :=
  Run a.config (prepare x w a pass b.present) x.work s b.finalWork t b.extracted

structure Finish (a : Api M) (x : World M) (w : Draft M) (pass : Pass)
    (b : Flush) (s t : State) : Prop where
  operations : Operations a x w pass b s t
  trees : Trees a x w pass b
  rows : QueueJournal.Sent x b t pass

-- Keep the pending state shared with the allocator. This matters on
-- a deferred pass. Immediate callbacks never inspect a pending hit
-- for a selected page, including when an adoption preceded the scan.
def Scanned (x : World M) (m : Durability) (s : State) (stop : Option Nat)
    (b : Flush) :=
  ∃ raw data system d u out,
    QueueIndex.Loaded x m raw data system ∧
    SweepPlan.both x.window x.db.clock m data system = some (d, u) ∧
    SweepPlan.perform m s.pending (NativeSweep.before m d u stop) = some out ∧
    b = NativeSweep.supply b system d u stop out

def Interrupted (x : World M) (s : State) (e : ReturnCode.Early) (b : Flush) :=
  match Driver.Loops.stage e with
  | .skipped => b.extracted = [] ∧ b.processed = []
  | .failed => ∃ n, Scanned x e.mode s (some n) b
  | .finished => Scanned x e.mode s none b

def Law :=
  ∀ M (a : Api M) x w s, Valid a x → Linked a x s →
    (∀ root binding j t recorded, Directory a x w s root binding j t recorded →
      DataFlush a x w root binding j ∧ Linked a (x.flushed w root j) (shut t s) ∧
        recorded.Nodup ∧ ∀ p, p ∈ recorded → p ∈ j.ledger.members) ∧
    (∀ e b t, Interrupted x s e b → Operations a x w (.normal e.mode) b s t →
      Driver.Loops.Stopped x e b ∧
      Cleanup a.config (prepare x w a (.normal e.mode) b.present)
        x.work b.finalWork b.extracted) ∧
    ∀ m b t, x.db.leak ≠ .openTable → w.pending = none → Scanned x m s none b →
      Finish a x w (.normal m) b s t →
      Driver.Loops.Executed x m b ∧ Prepared a x w (.normal m) b ∧
        Aligned a.config x.window.durable b.finalWork t ∧ Current b.finalWork t

end MVCC.NativePrepare
