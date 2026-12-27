-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Boundary

namespace MVCC.Isolation.Driver
open Reclaim

-- The freed tables and in-memory vectors at the two scans. M3 supplies
-- key order, pagination, decoding and agreement with the journal,
-- independently of any cutoff or callback result.
structure Row where
  key : Key
  pages : List Nat

def Appears (rows : List Row) (k : Key) (p : Nat) :=
  ∃ r, r ∈ rows ∧ r.key = k ∧ p ∈ r.pages

-- The DATA_FREED_TABLE after durable publication. All in-memory
-- retirements were flushed.
def Exact (d : Disk) (rows : List Row) :=
  ∀ k p, Appears rows k p ↔
    ∃ a, d.journal p = some a ∧ a.family = .data ∧ a.retired = some k

-- The service includes every pagination key in order. System rows
-- can be empty after diverting pages to an immediate drain.
structure RowOrder (f : Family) (rows : List Row) : Prop where
  order : rows.Pairwise (fun r s => r.key.before s.key)
  unique : (rows.flatMap Row.pages).Nodup
  nonempty : f = .data → ∀ r, r ∈ rows → r.pages ≠ []

structure Decoded (d : Disk) (rows : List Row) : Prop where
  shape : RowOrder .data rows
  index : Exact d rows

-- The exclusive upper bound has pagination id zero. Preserve the
-- order of both the iterator and the pages in each selected record.
def collect (hi : Nat) : List Row → List Nat
  | [] => []
  | r :: rs =>
    if r.key.id < hi then r.pages ++ collect hi rs else collect hi rs

def pages (w : Window) (purge : Nat) (rows : List Row) :=
  collect (high w (.after purge)) rows

def Due (w : Window) (purge : Nat) (d : Disk) (p : Nat) :=
  ∃ a k, d.journal p = some a ∧ a.family = .data ∧ a.retired = some k ∧
    Allows w.pins (w.latest + 1) k.id ∧ (purge ≠ sentinel → k.id ≤ purge)

def bounded (purge : Nat) := decide (purge ≠ sentinel)

-- For an ordinary ExclusiveWriter this call is enabled. Only internal
-- maintenance can disable it. A service reply for work following the
-- extraction is consulted only if the closure ran.
def select (purge : Nat) (job : Outcome.Job) : List Nat → Outcome.Sweep
  | [] => .empty (bounded purge)
  | p :: ps => .freed (bounded purge) p ps job

def Needs (w : Window) (purge : Nat) (d : Disk) := ∃ p, Due w purge d p

def ScanLaw :=
  ∀ w purge d rows, Exact d rows →
    let xs := pages w purge rows
    argument w (.after purge) = some (high w (.after purge)) ∧
    (∀ p, p ∈ xs ↔ Due w purge d p) ∧
    (xs ≠ [] ↔ Needs w purge d) ∧
    CommitCode.flagged xs (.lit 0) = some (.lit (Slots.bit (!xs.isEmpty))) ∧
    ∀ job, select purge job xs = .empty (bounded purge) ↔ ¬Needs w purge d

end MVCC.Isolation.Driver
