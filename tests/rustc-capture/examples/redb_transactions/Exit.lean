-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Install

namespace MVCC.Isolation
open Reclaim Writers
variable {M : Type}

-- Dropping the write transaction applies pending abort cleanup even
-- when the writer has skipped rollback_all. Unreturned private pages
-- remain occupied in the arena and grant no future allocation.
-- Marking removes work hints independently of the allocator changes.
-- A later error leaves the completed sweep's removals in place.
def discardAfter (x : World M) (w : Draft M) (e : End) (d : Disk)
    (processed : List Nat) : World M :=
  let db := finish x.db w e
  let t := x.tracker.finish false
  let keep := t.work.filter fun i => !(processed.contains i)
  ⟨db, { t with work := keep }, Work.start d db.clock,
    x.source, false, none, x.missedPin⟩

def discard (x : World M) (w : Draft M) (e : End) (d : Disk) : World M :=
  discardAfter x w e d []

def rollback (h : Work) : Rollback → Disk
  | .clean | .growthError => (undo h h.ledger.members).disk
  | .ioError => h.disk

def World.changed (x : World M) :=
  !x.tracker.saves.created.isEmpty || !x.tracker.saves.deleted.isEmpty

def allowed (x : World M) (mode : Durability) :=
  mode = .deferred →
    x.tracker.saves.created = [] ∧ x.tracker.saves.deleted = []

-- A staged root replaces this table in the directory *inside* commit.
-- Finalizing checksums can change neither the table page nor its length.
-- A different table's flush can move the directory even when this
-- table is unchanged. Preserve its exact binding in that case, including
-- the distinction between an absent table and an empty one.
def stamp (r : Root) := r.map fun t => (t.page, t.count)

def World.flushed (x : World M) (w : Draft M) (directory : Root)
    (j : Work) : World M :=
  { x with
    db := { x.db with writer := some (finishData w directory j.ledger.members) }
    work := j
    dirty := true }

structure DataFlush (a : Api M) (x : World M) (w : Draft M)
    (directory : Root) (finalized : Option Root) (j : Work) : Prop where
  live : x.active w
  closed : x.db.leak ≠ .openTable
  ops : Actions a.config none x.work j
  same : match w.pending with
    | none => a.resolve x.store w.version.user.root = finalized
    | some staged => ∃ t, finalized = some t ∧ stamp staged = stamp t
  found : a.resolve j.disk.arena.store directory = finalized
  tree : a.tableTree j.disk.arena.store (finalized.getD none) w.version.user.data

-- After publication a failure cannot undo the installed user root.
-- Use the successor id only when the second memory call succeeds. The
-- synthetic start names that private system epoch, with the same writer
-- lock held throughout. No client action can occur between the calls.
-- This safety relation also covers disabled post-commit processing.
-- Driver.Call restricts ordinary commits by executing the sweep.
-- Here processed is the tracker's list of removals. Driver supplies
-- it from the sweep or an empty list if marking has not been reached.
inductive Exit (a : Api M) :
    World M → Draft M → End → World M → Prop where
  | flush {x draft directory finalized j w e y}
      (data : DataFlush a x draft directory finalized j)
      (commit : writes e = true ∨ ∃ m, e = .before m)
      (next : Exit a (x.flushed draft directory j) w e y) : Exit a x w e y
  | early {x w j} (m : Durability) (live : x.active w) (mode : allowed x m)
      (closed : x.db.leak ≠ .openTable)
      (partialWork : Actions a.config none x.work j) :
      Exit a x w (.before m) (discard x w (.before m) j.disk)
  | cancel {x w j} (why : Cause) (how : Rollback) (live : x.active w)
      (valid : Cancellation.Legal (.cancel why how))
      (ops : Actions a.config none x.work j) :
      Exit a x { w with allocated := j.ledger.members } (.cancel why how)
        (discard x w (.cancel why how) (rollback j how))
  | storage {x w j} (live : x.active w) (ops : Actions a.config none x.work j) :
      Exit a x { w with allocated := j.ledger.members } .storageDrop
        (discard x w .storageDrop j.disk)
  | before {x w j xs} (m : Durability) (rows : Nat → Nat → Prop) (live : x.active w)
      (mode : allowed x m) (closed : x.db.leak ≠ .openTable)
      (ops : Cleanup a.config (prepare x w a (.normal m) rows) x.work j xs)
      (processed : List Nat) :
      Exit a x w (.before m) (discardAfter x w (.before m) j.disk processed)
  | refused {x w} (m : Durability) (b : Flush)
      (live : x.active w) (mode : allowed x m)
      (ready : Prepared a x w (.normal m) b) :
      Exit a x (b.close w) (.before m)
        (discardAfter x (b.close w) (.before m) b.finalWork.disk b.processed)
  | installed {x w y} (m : Durability) (b : Flush) (failed : Bool)
      (live : x.active w) (mode : allowed x m)
      (first : Publication a x w (.normal m) b failed y) :
      Exit a x (b.close w) (.installed m failed) y
  | interrupted {x w y j xs} (b : Flush) (rows : Nat → Nat → Prop) (live : x.active w)
      (first : Publication a x w (.normal .immediate) b false y)
      (ops : Cleanup a.config (prepare y (start y.db) a
        (.epilogue x.tracker.saves.horizon) rows) y.work j xs) :
      Exit a x (b.close w) (.installed .immediate true)
        (discard y (start y.db) (.before .deferred) j.disk)
  | epilogue {x w y z} (b second : Flush) (failed : Bool) (live : x.active w)
      (first : Publication a x w (.normal .immediate) b false y)
      (room : fits (fresh y.db))
      (last : Publication a y.start (start y.db)
        (.epilogue x.tracker.saves.horizon) second failed z) :
      Exit a x (b.close w) (.epilogue second.system failed) z

def Returned (y : World M) (w : Draft M) (e : End) :=
  ∃ xs, returnedPages w e = some xs ∧ xs.Nodup ∧
    ∀ p, p ∈ xs → y.store p = none ∧ Pages.page p ∈ y.disk.arena.pool

-- If a table was staged, resolve the published directory in the final
-- store. Otherwise follow the unchanged binding across directory writes.
def Connected (a : Api M) (x : World M) (draft w : Draft M) (e : End)
    (y : World M) :=
  draft.version.user.id = w.version.user.id ∧
  draft.version.user.data = w.version.user.data ∧
  (writes e = true →
    match draft.pending with
    | none => a.resolve x.store draft.version.user.root =
        a.resolve y.store w.version.user.root
    | some table => ∃ u, a.resolve y.store w.version.user.root = some u ∧
        stamp table = stamp u)

-- The public transition includes the *exact* header, readers, repair
-- and invalidation flags, clock and retained writer guards. System metadata or
-- allocations may have changed between the final edit and publication.
def Ended (a : Api M) (x : World M) (w : Draft M) (e : End) (y : World M) :=
  Valid a y ∧ Survivors a x y ∧
    (∃ draft, x.active draft ∧ Connected a x draft w e y) ∧
    y.db = finish x.db w e ∧ Transition x.db w e ∧ Returned y w e

def ExitLaw :=
  ∀ M (a : Api M) x w e y, Laws a → Valid a x → Exit a x w e y →
    Ended a x w e y

end MVCC.Isolation
