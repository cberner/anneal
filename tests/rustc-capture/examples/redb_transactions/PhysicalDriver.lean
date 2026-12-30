-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RestoreRows
import NativeDispatch

namespace MVCC.PhysicalDriver
open Reclaim Isolation
open ServiceOps (State)
open NativePrepare (Linked)
open NativeDispatch (Usable)

variable {M : Type}

-- PageAllocator::new creates a new set for each writer. The bitmap
-- and pending state live on TransactionalMemory, across writers.
def newWriter (s : State) : State :=
  ⟨⟨s.alloc.bitmap, s.alloc.free, Shards.empty, .track [], [], [], []⟩, s.pending⟩

def initial (bits : BitmapOps.Grid) (pool : Pool) : State :=
  ⟨⟨bits, pool, Shards.empty, .ignore, [], [], []⟩, Unpersisted.clear⟩

def beginWith (a : Api M) (m : M) (pool : Pool) (bits : BitmapOps.Grid) :=
  Starts a m pool ∧ a.config.hash = Shards.hash ∧ BitmapPool.Lists bits pool

-- Tree operations report the bytes and links produced by their
-- service. The same private allocator supplies every edit, including
-- the internal edits of a bulk operation.
inductive ChangeOf (a : Api M) (x : World M) (w : Draft M) (j : Work) :
    Change M → Prop where
  | update (k : Blob) (v old : Option Blob) (directory table : Root) (m : M)
      (system : Root) (found : a.present j.disk.arena.store directory)
      (tree : a.update x.store (a.effective x.store w.version.user.root w.pending)
        w.version.user.data k v old j.disk.arena.store table m) :
      ChangeOf a x w j (change (.update k v old) directory m system j (some table))
  | bulk (ps : List Patch) (directory system : Root) (pending : Option Root) (m : M)
      (effects : Writers.Series a.table w.version.user.data ps m)
      (tree : a.privateTree j.disk.arena.store directory pending m) :
      ChangeOf a x w j (change (.bulk ps) directory m system j pending)
  | move (root system : Root) (pending : Option Root)
      (found : pending.isSome = true → a.present j.disk.arena.store root)
      (tree : a.relocate x.store (a.effective x.store w.version.user.root w.pending)
        j.disk.arena.store (a.effective j.disk.arena.store root pending)) :
      ChangeOf a x w j (change .relocate root w.version.user.data system j pending)

-- The part belongs to the physical row in DATA_FREED_TABLE.
-- The row order and unique page check make the lookup single-valued.
def part (rows : List Driver.Row) (p : Nat) :=
  ((QueueIndex.locations rows p).head?.map Key.part).getD 0

-- These inputs do not carry actions, allocator grants, scan effects,
-- publication decisions or a proof of an abstract transition. A reader
-- still supplies its local constructor, destructor or query reply.
inductive Invoke (a : Api M) (x : World M) (s : State) :
    Driver.Input M → World M → State → Prop where
  | read {op y} (access : Reading a x op y) :
      Invoke a x s (.client (.read op)) y s
  | start (slot : Writers.canStart x.db) :
      Invoke a x s (.client .start) x.start (newWriter s)
  | failedStart (issued : Bool) (slot : Writers.canStart x.db) :
      Invoke a x s (.client .admin) (x.failedStart issued)
        { s with alloc := RollbackOps.discard s.alloc }
  | inspect {w} (q : Query) (v : Answer) (active : x.active w)
      (seen : a.inspect x.store w q v) :
      Invoke a x s (.client (.inspect w.version.user.id q v)) x.opened s
  | openTable {w} (active : x.active w) (found : a.present x.store w.version.user.root) :
      Invoke a x s (.client .admin) x.opened s
  | forget {w} (table : Bool) (active : x.active w) :
      Invoke a x s (.client .admin) (x.forget table) s
  | save {w} (own : Bool) (active : x.active w) (clean : x.dirty = false) :
      Invoke a x s (.client .admin)
        (x.savepoints (x.tracker.saves.add x.current.user own)) s
  | drop (n : Nat) :
      Invoke a x s (.client .admin) (x.savepoints (x.tracker.saves.drop n)) s
  | delete {w p} (active : x.active w) (mem : p ∈ x.tracker.saves.live)
      (persistent : p.persistent = true) :
      Invoke a x s (.client .admin) (x.savepoints (x.tracker.saves.delete p.name)) s
  | paginate {w} (rows : List Driver.Row) (active : x.active w)
      (valid : QueueIndex.check x.now .data rows = true) :
      Invoke a x s (.client .admin) (x.paginate (part rows)) s
  | system {w j t} (root : Root) (active : x.active w)
      (ops : MemoryOps.Run a.config x.work s.alloc j t)
      (same : a.privateFrame x.store j.disk.arena.store w.version.user.root w.pending) :
      Invoke a x s (.client .admin) (metadata x w root j) { s with alloc := t }
  | change {w j t c} (active : x.active w)
      (ops : MemoryOps.Run a.config x.work s.alloc j t) (edit : ChangeOf a x w j c) :
      Invoke a x s (.client (.change c)) (x.edit w c j) { s with alloc := t }
  | restore {w j xs ps u t} (p : Savepoint M) (root : Root)
      (active : x.active w) (live : x.tracker.saves.Usable p)
      (reset : RollbackOps.Restore x.work s.alloc xs u)
      (copy : RestoreRows.Copy x s.pending p.snap.id ps)
      (ops : MemoryOps.Run a.config (undo x.work xs) { u with restored := ps } j t) :
      Invoke a x s (.client (.change (restored p root j))) (x.restore w p root j)
        { s with alloc := t }
  | commit {w quick req y t} (op : NativeDispatch.Commit a x s w quick req y t) :
      Invoke a x s (.commit w quick req) y t
  | cancel {w r y t} (op : NativeDispatch.Cancel a x s w r y t) :
      Invoke a x s (.cancel w r) y t

inductive Run (a : Api M) (x : World M) (s : State) :
    List (Driver.Input M) → World M → State → Prop where
  | nil : Run a x s [] x s
  | snoc {xs y t i z u} (past : Run a x s xs y t) (op : Invoke a y t i z u) :
      Run a x s (xs ++ [i]) z u

def Protected (a : Api M) (x : World M) (s : State) (v : Snapshot M) :=
  Permissions a x v ∧ (x.db.invalid = false →
    (∀ p, Reach a.config.links x.store (seed v.root) p →
      (Shards.remove s.alloc.privateSet p).1 = false ∧
      ∀ site fit, MemoryOps.allowed s.alloc p site fit = some (Gates.shared site)) ∧
    ∀ p b free, BitmapPool.Issue (s.alloc.arena x.work) s.alloc.bitmap p b free →
      Pages.Fresh x.store p ∧ Pages.Clear a.config.links (seed v.root) x.store p)

def Law :=
  ∀ M (a : Api M), Laws a →
    (∀ m pool bits, beginWith a m pool bits →
      Valid a (World.empty m pool) ∧ Linked a (World.empty m pool) (initial bits pool)) ∧
    ∀ x s xs y t, Valid a x → Usable a x s → Run a x s xs y t →
      Driver.Run a x xs y ∧ History a x (xs.map Driver.Input.event) y ∧
      Valid a y ∧ Usable a y t ∧
      (∀ v, Protects y v → Protected a y t v) ∧
      ∀ i z u, Invoke a y t i z u → Driver.Invoke a y i z ∧ Usable a z u

end MVCC.PhysicalDriver
