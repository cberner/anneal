-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativePrepare

namespace MVCC.RestoreRows
open Reclaim Isolation Isolation.Driver

variable {M : Type}

-- DATA_ALLOCATED_TABLE is paginated. The in-memory allocation map
-- has one set for each tracked id. Both ranges start at saved.next().
-- A repeated restore clears the data vector, including earlier edits.
def persisted (base : Nat) (rs : List Row) :=
  (rs.filter fun r => decide (base < r.key.id)).flatMap Row.pages

def pending (base : Nat) (s : Unpersisted.State) (keys : List Nat) :=
  (keys.filter fun id => decide (base < id)).flatMap s.byId

def read (base : Nat) (s : Unpersisted.State) (file : QueueIndex.File)
    (keys : List Nat) :=
  (QueueIndex.load file).map fun rs => persisted base rs ++ pending base s keys

-- Describe the allocation indexes for the lifetime covered by a
-- usable savepoint. Other epochs may have disabled tracking. Only
-- the persisted range after base is required from the table service.
structure Index (x : World M) (s : Unpersisted.State) (base : Nat)
    (rows : List Row) (keys : List Nat) : Prop where
  ordered : QueueIndex.check x.window.durable .data rows = true
  records : ∀ p i, base < i →
    ((∃ part, Appears rows ⟨i, part⟩ p) ↔
      i ≤ x.window.durable ∧ ∃ a, x.disk.journal p = some a ∧
        a.family = .data ∧ a.born = i)
  range : keys.Pairwise (fun i j => i < j)
  entries : ∀ i, base < i → (i ∈ keys ↔ s.byId i ≠ [])
  tracked : ∀ p a, x.disk.journal p = some a → a.family = .data →
    base < a.born → x.window.durable < a.born → s.allocation p = some a.born

def Copy (x : World M) (s : Unpersisted.State) (base : Nat) (ps : List Nat) :=
  ∃ file rows keys, QueueIndex.load file = some rows ∧ Index x s base rows keys ∧
    read base s file keys = some ps

def Requeued (x : World M) (s : ServiceOps.State) (base : Nat) (ps : List Nat) :=
  ps.Nodup ∧ (∀ p, p ∈ ps → (Shards.remove s.alloc.privateSet p).1 = false) ∧
    ∀ p, p ∈ ps ↔ base < x.now ∧
      ∃ a, x.disk.journal p = some a ∧ a.family = .data ∧ base < a.born

def Law :=
  ∀ M (a : Api M) x s base ps, Valid a x → NativePrepare.Linked a x s →
    Copy x s.pending base ps → Requeued x s base ps

end MVCC.RestoreRows
