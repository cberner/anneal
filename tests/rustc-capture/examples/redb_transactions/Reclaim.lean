-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Horizons
import Buddy
import TrackingCode
import RestoreCode
import Publication

namespace MVCC.Reclaim
open Pages

inductive Family where
  | data
  | system

-- An allocation spans [born, retired.id) for its own tree. The key
-- records the retirement epoch even if the row is flushed later.
-- Birth epoch and family are ghost information
-- retained even when the allocation log has already been purged.
structure Allocation where
  family : Family
  born : Nat
  retired : Option Key
  post : Bool

def Allocation.WellFormed (a : Allocation) (now : Nat) :=
  a.born ≤ now ∧ (a.post = true → a.family = .system) ∧
    ∀ k, a.retired = some k → a.born < k.id ∧ k.id ≤ now

def Allocation.spans (a : Allocation) (family : Family) (id : Nat) :=
  a.family = family ∧ a.born ≤ id ∧ ∀ k, a.retired = some k → id < k.id

abbrev Journal := Nat → Option Allocation

-- A single authoritative record per normalized page. Each data freed
-- record is in memory while its retirement is non-durable, then in
-- DATA_FREED_TABLE. System records are in SYSTEM_FREED_TABLE or the
-- current system drain. An unpersisted number has born > durable. The
-- reverse allocation index, the forward entry when tracking data, and
-- the epilogue subset all refer to this same allocation. The projection
-- assumes faithful finite maps/sets, correct page-list decoding, and
-- unique retirement within a single tree (M3). No separation between
-- different snapshots is assumed.
structure Disk where
  arena : Arena
  journal : Journal

def Inventory (size now : Nat) (d : Disk) :=
  Buddy.Valid size d.arena ∧ ∀ p a, d.journal p = some a →
    Live d.arena.store p ∧ a.WellFormed now

structure View where
  family : Family
  id : Nat
  root : Root

def userView {M} (s : Snapshot M) : View := ⟨.data, s.id, s.root⟩
def systemView {M} (v : Version M) : View := ⟨.system, v.user.id, v.system⟩

def Protected (w : Window) (v : View) :=
  v.id = w.latest ∨ v.id = w.durable ∨ v.family = .data ∧ v.id ∈ w.refs

def Image (links : Links) (d : Disk) (v : View) :=
  ∀ p, Reach links d.arena.store (seed v.root) p →
    ∃ a, d.journal p = some a ∧ a.spans v.family v.id

-- A successful remove from UnpersistedState.pages is the only path to
-- free_helper here. Data tracking can be disabled. If present, the
-- reverse entry tells the callback which allocation vector to update.
open Flow in
def claimed (pending tracked last : Bool) : Option Bool :=
  let ds := if !pending then [0] else
    if tracked then [1, 1, 0, Slots.bit last] else [1, 0]
  match (trace UnpersistedMir.take ds).bind List.getLast? with
  | some (.returned (.lit n)) =>
    match events UnpersistedMir.tryFree [n] [3, 6] with
    | some [.call 3 _ _, .returned (.lit 0)] => some false
    | some [.call 3 _ _, .call 6 _ [.input 1, .input 2, .input 3],
        .returned (.lit 1)] => some true
    | _ => none
  | _ => none

structure Scan where
  phase : Phase
  -- Presence includes an empty page list. A missing pagination key
  -- terminates a non-durable system scan of that transaction.
  present : Nat → Nat → Prop

def contiguous (scan : Scan) (k : Key) :=
  ∀ i, i ≤ k.part → scan.present k.id i

def low (w : Window) (hi : Nat) := first hi w.work

def eligible (w : Window) (scan : Scan) (family : Family) (k : Key) :=
  ∃ hi, argument w scan.phase = some hi ∧
    match scan.phase with
    | .durable _ => k.before ⟨hi, 0⟩
    | .after _ => family = .data ∧ k.before ⟨hi, 0⟩
    | .deferred _ =>
      k.between (low w hi) hi ∧
        match family with
        | .data => w.durable < k.id
        | .system => k.id ∈ w.work ∧ contiguous scan k

-- Deferred scans leave each unsuccessful claim in its original row.
-- Direct drains handle system pages retired by this publication. They
-- have no user aliases and cannot run until the new roots are installed.
inductive Method where
  | queued (scan : Scan)
  | direct (durability : Durability)

def pending (w : Window) (a : Allocation) := decide (w.durable < a.born)

def canClaim (w : Window) (a : Allocation) :=
  ∀ tracked last, claimed (pending w a) tracked last = some true

def Selected (w : Window) (method : Method) (a : Allocation) :=
  ∃ k, a.retired = some k ∧
    match method with
    | .queued scan =>
      eligible w scan a.family k ∧
      match scan.phase with
      | .deferred _ => canClaim w a
      | _ => True
    | .direct mode =>
      a.family = .system ∧ k.id = w.latest ∧
      match mode with
      | .immediate => w.durable = w.latest
      | .deferred => canClaim w a

def erase (j : Journal) (p : Nat) : Journal :=
  fun q => if q = p then none else j q

def release (d : Disk) (p : Nat) : Disk :=
  ⟨Buddy.release d.arena p, erase d.journal p⟩

-- Process one callback at a time. The scan sees a fixed snapshot of
-- work keys. It can stop on an error. The safety law holds on every
-- prefix, independently of page order and pagination.
inductive Drain (w : Window) (method : Method) : Disk → List Nat → Disk → Prop where
  | done {d} : Drain w method d [] d
  | step {d p a xs t} (atPage : d.journal p = some a)
      (pick : Selected w method a) (tail : Drain w method (release d p) xs t) :
      Drain w method d (p :: xs) t

def Unchanged (links : Links) (d t : Disk) (v : View) :=
  Image links t v ∧ Preserves links (seed v.root) d.arena.store t.arena.store

def SafeDrain (w : Window) (size : Nat) (d : Disk) (xs : List Nat) (t : Disk) :=
  Inventory size w.latest t ∧ xs.Nodup ∧
  (∀ p, p ∈ xs → t.journal p = none ∧ t.arena.store p = none ∧
    page p ∈ t.arena.pool) ∧
  (∀ p, p ∉ xs → t.journal p = d.journal p ∧ t.arena.store p = d.arena.store p) ∧
  ∀ links v, Protected w v → Image links d v →
    Unchanged links d t v ∧
    (∀ p, p ∈ xs → Clear links (seed v.root) d.arena.store p) ∧
    ∀ p rest, Buddy.Grant t.arena p rest →
      Fresh t.arena.store p ∧ Clear links (seed v.root) d.arena.store p

-- Both directions matter. In particular, a retirement *at* the oldest
-- reader qualifies, including its last pagination key. The lower bound
-- can exceed the upper bound when the oldest hint is still too young.
def TableBounds :=
  ∀ w present k tx f,
    (eligible w ⟨.durable tx, present⟩ f k ↔ Allows w.pins tx k.id) ∧
    (eligible w ⟨.deferred tx, present⟩ f k ↔
      (low w (limit tx w.secondary) ≤ k.id ∧ Allows w.secondary tx k.id) ∧
      match f with
      | .data => w.durable < k.id
      | .system => k.id ∈ w.work ∧ ∀ i, i ≤ k.part → present k.id i) ∧
    ∀ purge, eligible w ⟨.after purge, present⟩ f k ↔
      f = .data ∧ Allows w.pins (w.latest + 1) k.id ∧
        (purge ≠ sentinel → k.id ≤ purge)

def Law :=
  TableBounds ∧
  (∀ pending tracked last, claimed pending tracked last = some pending) ∧
  (∀ w scan family k, eligible w scan family k →
    k.id < high w scan.phase) ∧
  (∀ w m a v, Ready w → a.WellFormed w.latest → Protected w v →
    Selected w m a → ¬a.spans v.family v.id) ∧
  ∀ w m size d xs t, Ready w → Inventory size w.latest d →
    Drain w m d xs t → SafeDrain w size d xs t

end MVCC.Reclaim
