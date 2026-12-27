-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Continuation

namespace MVCC.Isolation.Driver
open Reclaim

variable {M : Type}

-- Inputs at process_freed_pages or process_freed_pages_nondurable.
-- Use the old rows after restore. Records newly inserted under the
-- writer id cannot pass the upper bound (CleanupLaw). In-memory
-- vectors use a single key per transaction. Their pagination when
-- eventually persisted matters only to the durable iterator.
def storedKey (m : Durability) (f : Family) (k : Key) :=
  match m, f with
  | .deferred, .data => Key.mk k.id 0
  | _, _ => k

def available (w : Window) (m : Durability) (f : Family) (id : Nat) :=
  match m, f with
  | .deferred, .data => w.durable < id
  | _, _ => True

def Record (x : World M) (m : Durability) (f : Family) (k : Key) (p : Nat) :=
  ∃ a t, x.disk.journal p = some a ∧ a.family = f ∧ a.retired = some t ∧
    survives x.source.id a ∧ available x.window m f t.id ∧ storedKey m f t = k

structure Indexed (x : World M) (m : Durability) (f : Family)
    (rows : List Row) : Prop where
  shape : RowOrder f rows
  index : ∀ k p, Appears rows k p ↔ Record x m f k p

-- An empty system row still counts, even if the previous commit
-- diverted its entire contents to the direct drain. M3 supplies
-- the actual keys, including agreement of range and point lookup.
def HasKey (rows : List Row) (id part : Nat) :=
  ∃ r, r ∈ rows ∧ r.key.id = id ∧ r.key.part = part

structure Tables (x : World M) (m : Durability) (b : Flush)
    (data system : List Row) : Prop where
  user : Indexed x m .data data
  admin : Indexed x m .system system
  lookup : ∀ id i, b.present id i ↔ HasKey system id i
  past : ∀ id i, b.present id i → id ≤ x.now

def upper (x : World M) (m : Durability) :=
  high x.window ((Pass.normal m).phase x.db.clock)

-- The deferred data pass takes every in-memory vector in the
-- half-open range. The system pass also tests membership in the
-- work set. Both use the same work set until both scans have ended.
def candidate (x : World M) (m : Durability) (f : Family) (id : Nat) :=
  match m with
  | .immediate => true
  | .deferred =>
    decide (low x.window (upper x m) ≤ id) &&
      match f with
      | .data => true
      | .system => x.window.work.contains id

def candidates (x : World M) (m : Durability) (f : Family) (rows : List Row) :=
  rows.filter fun r => candidate x m f r.key.id

-- The system helper first collects candidate ids using range, then
-- performs sequential gets starting at part zero. Stop at the first
-- gap even when higher keys for that id occurred in the iterator.
def allParts (test : Nat → Bool) : Nat → Bool
  | 0 => test 0
  | i + 1 => allParts test i && test (i + 1)

def consecutive (rows : List Row) (k : Key) :=
  allParts (fun i =>
    rows.any fun r => r.key.id == k.id && r.key.part == i) k.part

def visits (m : Durability) (f : Family) (rows : List Row) (k : Key) :=
  match m, f with
  | .deferred, .system => consecutive rows k
  | _, _ => true

def claimable (x : World M) (m : Durability) (p : Nat) :=
  match m with
  | .immediate => true
  | .deferred =>
    match x.disk.journal p with
    | none => false
    | some a => pending x.window a

def callbacks (x : World M) (m : Durability) (f : Family) (rows : List Row) :=
  let found := (candidates x m f rows).filter fun r => visits m f rows r.key
  (collect (upper x m) found).filter (claimable x m)

-- process_unpersisted_data_freed pushes once per in-memory vector.
-- Only the paginated tables compare each id against the preceding id.
def grouped (m : Durability) (f : Family) :=
  match m, f with
  | .deferred, .data => false
  | _, _ => true

def processed (x : World M) (m : Durability) (f : Family) (rows : List Row) :=
  reportedIds (grouped m f) (upper x m) none (candidates x m f rows)

-- Specification of the two completed scans. SweepTraceProof derives
-- both output lists from the iterations on the supplied rows.
def Complete (x : World M) (m : Durability) (b : Flush) :=
  ∃ data system, Tables x m b data system ∧
    b.extracted = callbacks x m .data data ++ callbacks x m .system system ∧
    b.processed = processed x m .data data ++ processed x m .system system

def scan (x : World M) (m : Durability) (b : Flush) : Scan :=
  ⟨(Pass.normal m).phase x.db.clock, b.present⟩

def Prior (x : World M) (m : Durability) (b : Flush) (p : Nat) :=
  ∃ a, x.disk.journal p = some a ∧ survives x.source.id a ∧
    Selected x.window (.queued (scan x m b)) a

-- Processing a transaction id does not require a successful claim.
-- A system id is reported even if its very first pagination key is
-- absent. The data and system vectors are deduplicated separately.
def InRange (x : World M) (m : Durability) (f : Family) (id : Nat) :=
  match m with
  | .immediate => Allows x.window.pins x.db.clock id
  | .deferred =>
    (low x.window (limit x.db.clock x.window.secondary) ≤ id ∧
      Allows x.window.secondary x.db.clock id) ∧
    match f with
    | .data => x.window.durable < id
    | .system => id ∈ x.window.work

def Reported (x : World M) (m : Durability) (b : Flush) (id : Nat) :=
  (InRange x m .data id ∧ ∃ i p, Record x m .data ⟨id, i⟩ p) ∨
  (InRange x m .system id ∧ ∃ i, b.present id i)

structure Coverage (x : World M) (m : Durability) (b : Flush) : Prop where
  decoded : argument x.window (scan x m b).phase = some (upper x m)
  pages : ∀ p, p ∈ b.extracted ↔ Prior x m b p
  ids : ∀ id, id ∈ b.processed ↔ Reported x m b id

structure Swept (x : World M) (m : Durability) (b : Flush) : Prop where
  coverage : Coverage x m b
  removed : ∀ p, Prior x m b p → b.finalWork.disk.journal p = none
  retained : ∀ p a, b.finalWork.disk.journal p = some a → survives x.source.id a →
    ¬Selected x.window (.queued (scan x m b)) a

-- Even after installation and the direct drain, the epilogue cannot
-- encounter an old retirement that belonged to the first sweep.
def Floor (x y : World M) :=
  ∀ p a k, y.disk.journal p = some a → a.retired = some k →
    upper x .immediate ≤ k.id

-- In particular, dropping the last pin before this sweep cannot
-- cause another publication on its own. All old rows are in range.
-- With no new data retirements the post-commit table must be empty.
def Quiet (x : World M) (b : Flush) :=
  x.now < upper x .immediate ∧
    ∀ p, ¬DataRow (b.plan x (.normal .immediate)) x.now b.finalWork.disk p

structure FirstPass (x : World M) (b : Flush) (y : World M) : Prop where
  floor : Floor x y
  quiet : Quiet x b → Decoded y.disk [] ∧ ∀ purge, ¬Needs y.window purge y.disk

def PreLaw :=
  (∀ M (x : World M) m b, Complete x m b → Coverage x m b) ∧
  ∀ M (a : Api M) x w m b, Prepared a x w (.normal m) b → Complete x m b →
    Swept x m b ∧ (m = .immediate → Valid a x → x.active w →
      FirstPass x b (primary x w b))

end MVCC.Isolation.Driver
