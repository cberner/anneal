-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import World

namespace MVCC.Isolation
open Reclaim

-- A successful open gets a name once. Dependent handles all carry the
-- name of their *registration* in addition to their own handle name.
-- Reject covers a busy writer, refused close, absent or mistyped table,
-- invalid savepoint, failed query and other calls with no visible effect.
inductive Access where
  | begin (i : Nat)
  | failed (why : Readers.Failure)
  | attach (i : Nat) (parent child : Handle)
  | owned (i : Nat) (parent : Handle) (action : Take)
  | drop (i : Nat) (h : Handle)
  | answer (i : Nat) (h : Handle) (q : Query) (v : Answer)
  | reject

variable {M : Type}

-- Keep a borrowed owner's reference live for the duration of a loan.
-- The guard proof even permits the stronger test of closing an owner
-- while a dependent still has a handle. An observation executes against
-- the *current store* and the root carried by that registration. There
-- is no reference to the acquisition map in the observation premise.
inductive Reading (a : Api M) (x : World M) : Access → World M → Prop where
  | begin : Reading a x (.begin x.db.readers.next) x.acquire
  | failed (why) : Reading a x (.failed why) x
  | reject : Reading a x .reject x
  | attach {i g} (parent : Handle) (k : Kind)
      (atI : x.db.readers.active i = some g) (live : parent ∈ g.users)
      (valid : dependent parent.kind k) (found : a.admits x.store g.snap.root k) :
      Reading a x (.attach i parent ⟨x.db.readers.next, k⟩)
        (x.readers (x.db.readers.attach i g k))
  | owned {i g} (parent : Handle) (action : Take)
      (atI : x.db.readers.active i = some g) (live : parent ∈ g.users)
      (kind : parent.kind = action.parent)
      (seen : action.observed (a.read x.store g.snap.root)) :
      Reading a x (.owned i parent action) (x.collect i g action.output)
  | drop {i g} (h : Handle) (atI : x.db.readers.active i = some g)
      (live : h ∈ g.users) :
      Reading a x (.drop i h) (x.readers (x.db.readers.release i g h))
  | answer {i h s} (q : Query) (v : Answer) (has : x.owns i h s)
      (use : serves h.kind q) (seen : a.read x.store s.root q v) :
      Reading a x (.answer i h q v) x

-- All actions associated with staging system-only updates may be
-- scheduled before or after a tracker operation. They do not change
-- user content, and cannot enable creation of a new savepoint after
-- the user tree has been opened for editing.
def metadata (x : World M) (w : Draft M) (system : Root) (j : Work) : World M :=
  let user := w.version.user
  let c : Change M := ⟨.relocate, user.root, user.data, system, j.ledger.members, w.pending⟩
  { x.edit w c j with dirty := x.dirty }

-- A deferred data retirement has an id but no physical pagination
-- key until the next durable writer detaches the surviving vectors.
-- Only that part of the ghost journal may acquire a new part number.
-- The ordered client computes it from the actual 400-page chunks.
def World.pageKey (x : World M) (part : Nat) (family : Family) (k : Key) :=
  match family with
  | .system => k
  | .data =>
    if x.window.durable < k.id ∧ k.id ≤ x.source.id then ⟨k.id, part⟩ else k

def World.numbered (x : World M) (part : Nat) (a : Allocation) :=
  { a with retired := a.retired.map (x.pageKey part a.family) }

def World.paginate (x : World M) (part : Nat → Nat) : World M :=
  let journal := fun p => (x.disk.journal p).map (x.numbered (part p))
  { x with work := { x.work with disk := { x.disk with journal } } }

inductive Admin (a : Api M) (x : World M) : World M → Prop where
  | failedStart (issued : Bool) (free : Writers.canStart x.db) :
      Admin a x (x.failedStart issued)
  -- Open an existing table, even if closed without reading or editing.
  -- Materializing a new table also changes the directory (Mutation.bulk).
  | openTable {w} (active : x.active w) (found : a.present x.store w.version.user.root) :
      Admin a x x.opened
  | forget {w} (table : Bool) (active : x.active w) :
      Admin a x (x.forget table)
  | save {w} (own : Bool) (active : x.active w) (clean : x.dirty = false) :
      Admin a x (x.savepoints (x.tracker.saves.add x.current.user own))
  | drop (n : Nat) : Admin a x (x.savepoints (x.tracker.saves.drop n))
  | delete {w p} (active : x.active w) (mem : p ∈ x.tracker.saves.live)
      (persistent : p.persistent = true) :
      Admin a x (x.savepoints (x.tracker.saves.delete p.name))
  | paginate {w} (part : Nat → Nat) (active : x.active w) :
      Admin a x (x.paginate part)
  | system {w j} (root : Root) (active : x.active w)
      (ops : Actions a.config none x.work j)
      (same : a.privateFrame x.store j.disk.arena.store w.version.user.root w.pending) :
      Admin a x (metadata x w root j)

def change (op : Edit M) (r : Root) (m : M) (system : Root) (j : Work)
    (pending : Option Root) : Change M :=
  ⟨op, r, m, system, j.ledger.members, pending⟩

def restored (p : Savepoint M) (system : Root) (j : Work) :=
  change (.restore p.snap) p.snap.root p.snap.data system j none

-- M3 supplies the per-operation byte, tree, directory and move effects.
-- Ownership tests and allocation grants belong to Actions. Its input is
-- the same ledger and pool left by the preceding operation.
inductive Mutation (a : Api M) (x : World M) : Change M → World M → Prop where
  | update {w j} (k : Blob) (v old : Option Blob) (directory table : Root) (m : M)
      (system : Root) (active : x.active w) (ops : Actions a.config none x.work j)
      (found : a.present j.disk.arena.store directory)
      (tree : a.update x.store (a.effective x.store w.version.user.root w.pending)
        w.version.user.data k v old j.disk.arena.store table m) :
      Mutation a x (change (.update k v old) directory m system j (some table))
        (x.edit w (change (.update k v old) directory m system j (some table)) j)
  | bulk {w j} (ps : List Patch) (directory system : Root) (pending : Option Root) (m : M)
      (active : x.active w) (ops : Actions a.config none x.work j)
      (effects : Writers.Series a.table w.version.user.data ps m)
      (tree : a.privateTree j.disk.arena.store directory pending m) :
      Mutation a x (change (.bulk ps) directory m system j pending)
        (x.edit w (change (.bulk ps) directory m system j pending) j)
  | move {w j} (root system : Root) (pending : Option Root) (active : x.active w)
      (ops : Actions a.config none x.work j)
      (found : pending.isSome = true → a.present j.disk.arena.store root)
      (tree : a.relocate x.store (a.effective x.store w.version.user.root w.pending)
        j.disk.arena.store (a.effective j.disk.arena.store root pending)) :
      Mutation a x (change .relocate root w.version.user.data system j pending)
        (x.edit w (change .relocate root w.version.user.data system j pending) j)
  | restore {w j} (p : Savepoint M) (system : Root) (reset : List Nat)
      (active : x.active w) (live : x.tracker.saves.Usable p)
      (once : reset.Nodup) (own : ∀ q, q ∈ reset → q ∈ x.work.ledger.members)
      (ops : Actions a.config none (undo x.work reset) j) :
      Mutation a x (restored p system j) (x.restore w p system j)

-- Administrative actions can consume a writer id or change system
-- metadata. The independent transaction log only needs the user map.
def SameWriter (x y : World M) :=
  (x.db.writer = none → y.db.writer = none) ∧
    ∀ w, x.active w → ∃ v, y.active v ∧ v.version.user = w.version.user

def Private (a : Api M) (x : World M) (c : Change M) (y : World M) :=
  ∃ w, x.active w ∧ Writers.Correct a.table w.version.user.data c ∧
    y.active (Writers.advance w c)

def Stable (a : Api M) (x y : World M) :=
  Valid a y ∧ Keeps a x y ∧ y.db.header = x.db.header

def Operations :=
  ∀ M (a : Api M) x, Laws a → Valid a x →
    (∀ op y, Reading a x op y → Stable a x y ∧ y.db.writer = x.db.writer) ∧
    (Writers.canStart x.db → Stable a x x.start ∧ Writers.Opened x.db) ∧
    (∀ y, Admin a x y → Stable a x y ∧ y.db.readers = x.db.readers ∧
      SameWriter x y) ∧
    ∀ c y, Mutation a x c y → Stable a x y ∧ y.db.readers = x.db.readers ∧
      Private a x c y

end MVCC.Isolation
