-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Work

namespace MVCC.Reclaim

-- Name denotes the (SavepointId, LocalSavepointId) pair. With one
-- database and no reload, allocation advances both counters together.
-- A persistent handle is a borrowed name. Dropping it leaves the
-- database's reference in place. An invalidated ephemeral handle is
-- unusable for restore but still owns a guard.
structure Savepoint (M : Type) where
  name : Nat
  snap : Snapshot M
  persistent : Bool
  valid : Bool

structure Saves (M : Type) where
  next : Nat
  live : List (Savepoint M)
  created : List Nat
  deleted : List Nat
  invalid : List Nat

namespace Saves
variable {M : Type}

def empty : Saves M := ⟨0, [], [], [], []⟩

def newer (a b : Savepoint M) := b.name < a.name ∧ b.snap.id ≤ a.snap.id

def Ordered (s : Saves M) :=
  (∀ p, p ∈ s.live → p.name < s.next) ∧ s.live.Pairwise newer

def pins (s : Saves M) := s.live.map Savepoint.snap
def Holds (s : Saves M) (x : Snapshot M) := x ∈ s.pins

def fresh (s : Saves M) (x : Snapshot M) (own : Bool) : Savepoint M :=
  ⟨s.next, x, own, true⟩

def add (s : Saves M) (x : Snapshot M) (own : Bool) : Saves M :=
  ⟨s.next + 1, s.fresh x own :: s.live,
    if own then s.next :: s.created else s.created, s.deleted, s.invalid⟩

def drop (s : Saves M) (n : Nat) : Saves M :=
  { s with live := s.live.filter fun p => p.persistent || p.name != n }

def delete (s : Saves M) (n : Nat) : Saves M :=
  { s with deleted := n :: s.deleted }

def Usable (s : Saves M) (p : Savepoint M) :=
  p ∈ s.live ∧ p.valid = true ∧ p.name ∉ s.invalid

def restore (s : Saves M) (p : Savepoint M) : Saves M :=
  let later := s.live.filter fun q => q.valid && decide (p.name < q.name)
  { s with
    deleted := (later.filter Savepoint.persistent).map Savepoint.name ++ s.deleted
    invalid := later.map Savepoint.name ++ s.invalid }

-- A deletion stays staged while abort is possible. At commit the
-- tracker releases deleted persistent entries. At abort it releases
-- entries newly created by this writer, even if also deleted by it.
def kept (s : Saves M) (commit : Bool) (p : Savepoint M) :=
  !p.persistent || !(if commit then s.deleted else s.created).contains p.name

def finish (s : Saves M) (commit : Bool) (p : Savepoint M) : Savepoint M :=
  { p with valid := p.valid && !(commit && s.invalid.contains p.name) }

def settle (s : Saves M) (commit : Bool) : Saves M :=
  ⟨s.next, (s.live.filter (s.kept commit)).map (s.finish commit), [], [], []⟩

-- This query precedes settle. It deliberately ignores staged deletions
-- only. A pending invalidation can leave the purge more conservative.
def survivors (s : Saves M) :=
  s.live.filter fun p => p.valid && !(s.deleted.contains p.name)

def oldest : List (Savepoint M) → Option (Savepoint M)
  | [] => none
  | p :: ps =>
    match oldest ps with
    | some q => some q
    | none => some p

def horizon (s : Saves M) :=
  match oldest s.survivors with
  | none => sentinel
  | some p => p.snap.id

def Effects (s : Saves M) :=
  (∀ x own, (∀ p, p ∈ s.live → p.snap.id ≤ x.id) →
    (s.add x own).Ordered ∧ (s.add x own).pins = x :: s.pins) ∧
  (∀ n, (s.drop n).Ordered ∧
    ∀ p, p ∈ (s.drop n).live ↔ p ∈ s.live ∧ (p.persistent = true ∨ p.name ≠ n)) ∧
  (∀ n, (s.delete n).pins = s.pins) ∧
  (∀ p, (s.restore p).pins = s.pins ∧ ∀ q, q ∈ s.live → p.name < q.name →
    ¬(s.restore p).Usable q) ∧
  (∀ b, (s.settle b).Ordered ∧ ∀ p, p ∈ (s.settle b).live ↔
    ∃ q, q ∈ s.live ∧ s.kept b q = true ∧ s.finish b q = p) ∧
  (s.survivors = [] ∧ s.horizon = sentinel ∨
    ∃ p, p ∈ s.survivors ∧ s.horizon = p.snap.id ∧
      ∀ q, q ∈ s.survivors → p.name ≤ q.name ∧ p.snap.id ≤ q.snap.id)

end Saves

-- Work flags only narrow a secondary scan. A durable commit clears all
-- ancestor pins even when the set of unprocessed ids is not empty.
structure Tracker (M : Type) where
  saves : Saves M
  pending : List Nat
  work : List Nat

variable {M : Type}

def Tracker.empty : Tracker M := ⟨Saves.empty, [], []⟩

def Tracker.window (t : Tracker M) (db : Database M) :=
  Reclaim.window db.header db.readers t.saves.pins t.pending t.work

def Tracker.finish (t : Tracker M) (commit : Bool) :=
  { t with saves := t.saves.settle commit }

def Tracker.publish (t : Tracker M) (id : Nat) (mode : Durability)
    (more : Bool) (processed : List Nat) : Tracker M :=
  let remaining := t.work.filter fun n => !(processed.contains n)
  match mode with
  | .immediate => ⟨t.saves, [], remaining⟩
  | .deferred =>
    ⟨t.saves, id :: t.pending, if more then id :: remaining else remaining⟩

-- One map entry per published deferred id. No key can collide with a
-- new writer (or the following system commit), even after abort gaps.
structure Pending (base now : Nat) (keys : List Nat) : Prop where
  unique : keys.Nodup
  bounds : ∀ i, i ∈ keys → base < i ∧ i ≤ now

def rows (base : Nat) (keys : List Nat) := keys.map fun i => (i, base)

-- The counts include other active locks and the persistent subset.
-- Check each first/last-lock decision against the same shared count
-- and fail if the map yields an unexpected durable ancestor.
def pinOnce (k n : Nat) :=
  (ReadCode.activeLocks n k).bind fun active =>
    ReadCode.update n TxReadMir.addRef (if active = 0 then [1, 0] else [0])

def releasePins (base k : Nat) : Nat → List Nat → Option Nat
  | n, [] => some n
  | n, i :: xs =>
    if i = base then
      (ReadCode.previous n).bind fun after =>
        (ReadCode.activeLocks after k).bind fun active =>
          (ReadCode.update n TxReadMir.removeRef [if active = 0 then 1 else 0]).bind
            fun count => releasePins base k count xs
    else none

-- n counts other active references and k counts persistent ones.
-- A durable flush takes the old map even if work hints survive it.
-- Its iteration order is immaterial since every value is the same.
def PinEffects (t : Tracker M) (base id : Nat) (more : Bool) (done : List Nat) :=
  let keep := t.work.filter fun key => !(done.contains key)
  let deferred := t.publish id .deferred more done
  let immediate := t.publish id .immediate more done
  let prior := rows base t.pending
  id ∉ t.pending ∧ Pending base id deferred.pending ∧
  Pending id id immediate.pending ∧ immediate.work = keep ∧
  ((CommitCode.record id base more).map fun out =>
    (out.1 :: prior, out.2 ++ keep)) = some (rows base deferred.pending, deferred.work) ∧
  ∀ n k, let total := n + k + t.pending.length
    pinOnce k total = some (total + 1) ∧
    (CommitCode.unpin prior).bind (releasePins base k total) = some (n + k)

def TrackerLaw :=
  ∀ M (t : Tracker M) base now id, Pending base now t.pending →
    base ≤ now → now < id → ∀ more done, PinEffects t base id more done

def Witness (db : Database M) (t : Tracker M) (s : Snapshot M) :=
  db.readers.Holds s ∨ t.saves.Holds s

-- Reader and savepoint references enter the same multiset. Savepoint
-- identity and guard ownership are independent of the multiplicity of
-- any particular transaction id.
def PinsLaw :=
  ∀ M (db : Database M) (t : Tracker M),
    (t.saves.Ordered → t.saves.Effects) ∧
    (db.readers.Valid → ∀ id, id ∈ (t.window db).refs ↔
      ∃ s, Witness db t s ∧ s.id = id) ∧
    ∀ size d scan xs u, db.readers.Valid → Ready (t.window db) →
      Inventory size (latest db.header).user.id d →
      Drain (t.window db) (.queued scan) d xs u →
      ∀ links s, Witness db t s → Image links d (userView s) →
        Unchanged links d u (userView s) ∧
        ∀ p, p ∈ xs → Pages.Clear links (seed s.root) d.arena.store p

end MVCC.Reclaim
