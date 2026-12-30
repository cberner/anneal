-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Queries

namespace MVCC.Isolation
open Reclaim

-- State between public operations. A writer has exactly one slot and
-- one private ledger. Its data tree starts at source, the latest local
-- commit or the last successful restore. source stays with the writer
-- even if the application immediately drops that savepoint.
structure World (M : Type) where
  db : Database M
  tracker : Tracker M
  work : Work
  source : Snapshot M
  dirty : Bool
  -- WriteTransaction.restored_transaction also distinguishes restoring
  -- a savepoint at the current id from starting without a restore.
  restoredId : Option Nat
  -- A failed deferred registration creates a journal entry without
  -- acquiring a reference to its durable ancestor. Invalidation blocks
  -- another writer, but readers may still drop their handles.
  missedPin : Bool

variable {M : Type}

namespace World

def current (x : World M) := latest x.db.header
def base (x : World M) := durable x.db.header
def now (x : World M) := x.current.user.id
def disk (x : World M) := x.work.disk
def store (x : World M) := x.disk.arena.store
def window (x : World M) := x.tracker.window x.db
def holds (x : World M) (s : Snapshot M) := Witness x.db x.tracker s
def active (x : World M) (w : Draft M) := x.db.writer = some w
def owns (x : World M) (i : Nat) (h : Handle) (s : Snapshot M) :=
  x.db.readers.Has i h s

-- A normalized empty starting state. Other starting clocks are allowed
-- by Valid, including ids consumed by startup synchronization.
def empty (m : M) (pool : Pool) : World M :=
  let d : Disk := ⟨⟨fun _ => none, pool⟩, fun _ => none⟩
  ⟨initialDB m, Tracker.empty, Work.start d 0, ⟨0, none, m⟩, false, none, false⟩

def readers (x : World M) (r : Readers M) :=
  { x with db := { x.db with readers := r } }

def collect (x : World M) (i : Nat) (g : Registration M) (op : Readers.Output) :=
  x.readers (x.db.readers.collect i g op.kinds)

def savepoints (x : World M) (s : Saves M) :=
  { x with tracker := { x.tracker with saves := s } }

def acquire (x : World M) :=
  x.readers (x.db.readers.install x.current.user)

def start (x : World M) : World M :=
  ⟨Writers.openWriter x.db, x.tracker, Work.start x.disk (fresh x.db),
    x.current.user, false, none, false⟩

def opened (x : World M) := { x with dirty := true }

def forget (x : World M) (table : Bool) :=
  { x with
    db := { x.db with leak := x.db.leak.add table }
    dirty := x.dirty || table }

def failedStart (x : World M) (issued : Bool) : World M :=
  let db := Writers.failedStart x.db issued
  { x with db := db, work := Work.start x.disk db.clock }

def edit (x : World M) (w : Draft M) (c : Change M) (j : Work) : World M :=
  { x with db := Writers.edit x.db w c, work := j, dirty := true }

def restore (x : World M) (w : Draft M) (p : Savepoint M)
    (system : Root) (j : Work) : World M :=
  let c : Change M := ⟨.restore p.snap, p.snap.root, p.snap.data, system,
    j.ledger.members, none⟩
  { x.edit w c j with
    source := p.snap
    restoredId := some p.snap.id
    tracker := { x.tracker with saves := x.tracker.saves.restore p } }

end World

-- The two components express different facts. A well-formed tree can
-- be read at this instant. Its allocation records say when that tree
-- could own each page, which will constrain the *next* operation.
structure Backed (a : Api M) (d : Disk) (s : Snapshot M) : Prop where
  tree : a.represents d.arena.store s.root s.data
  image : Image a.config.links d (userView s)

structure Registered (a : Api M) (x : World M) (s : Snapshot M) : Prop where
  backed : Backed a x.disk s
  bound : s.id ≤ x.now
  pending : x.base.user.id < s.id → s.id ∈ x.tracker.pending

def Based (current source : Snapshot M) : Option Nat → Prop
  | none => source = current
  | some id => id = source.id

structure Writing (a : Api M) (x : World M) (w : Draft M) : Prop where
  issued : Writers.Issued x.db w
  allocated : w.allocated = x.work.ledger.members
  tree : a.privateTree x.store w.version.user.root w.pending w.version.user.data
  fromPast : x.source.id ≤ x.now
  source : Backed a x.disk x.source
  origin : Based x.current.user x.source x.restoredId

-- The inactive secondary slot has no pin merely by virtue of its
-- bytes still being in the header. A superseded version is protected
-- through its registrations. After an irreversible error the latch
-- rules out re-entering the writer. Its abandoned volatile system
-- tree is no longer usable. The durable system tree remains protected.
structure Valid (a : Api M) (x : World M) : Prop where
  sound : Sound a.config x.now x.db.clock x.work
  readers : x.db.readers.Valid
  saves : x.tracker.saves.Ordered
  tracked : Pending x.base.user.id x.now x.tracker.pending
  current : Registered a x x.current.user
  base : Registered a x x.base.user
  pins : ∀ s, x.holds s → Registered a x s
  system : Image a.config.links x.disk (systemView x.base)
  localSystem : x.db.invalid = false → Image a.config.links x.disk (systemView x.current)
  writer : ∀ w, x.active w → Writing a x w

def Starts (a : Api M) (m : M) (pool : Pool) :=
  0 < a.config.size ∧ pool.Pairwise M1.separate ∧
    a.represents (fun _ => none) none m

-- A live read is enough to instantiate copy-on-write permissions,
-- regardless of whether the newest active writer predates the handle.
-- Read also includes all bounded traversals of the same logical map.
def Read (a : Api M) (x : World M) (s : Snapshot M) :=
  s.id ∈ x.window.refs ∧
    Result a x.store s.root s.data ∧
    Cow.Safe (a.config.scope x.db.clock (userView s)) x.work.heap ∧
    ∀ p, Reach a.config.links x.store (seed s.root) p →
      x.work.ledger.uncommitted a.config.hash p = some false ∧
      x.work.ledger.retire p = some .deferred

-- A shared immutable user page retains both its byte string and
-- outgoing references. Reapply this statement at any later operation.
def Keeps (a : Api M) (x y : World M) :=
  ∀ s, x.holds s → Preserves a.config.links (seed s.root) x.store y.store

def Invariant :=
  ∀ M (a : Api M), Laws a → (∀ m pool, Starts a m pool → Valid a (World.empty m pool)) ∧
  ∀ x, Valid a x →
    Ready x.window ∧
    (∀ s, x.holds s → Read a x s) ∧
    (∀ w, x.active w → ¬Writers.canStart x.db) ∧
    (x.db.invalid = true → ¬Writers.canStart x.db)

end MVCC.Isolation
