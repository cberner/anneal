-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Schedule

namespace MVCC.Isolation.Schedule
open Reclaim Anneal.Redb

-- Pin the pending secondary while the next writer has already
-- replaced key 3. Drop the transaction and retain an owned range.
-- Aborting returns page 1. The *next* writer reuses it.
def copy (x : State) (v : UInt8) :=
  x.start.work.issue cfg 1 (data v) []

def update (x : State) (v : UInt8) :=
  change (.update [3] (some [v]) (some [40])) x.current.user.root (pair v) none
    (copy x v) (some (root 1))

def draft (x : State) (v : UInt8) := Writers.advance (Writers.start x.db) (update x v)

def attempt (x : State) (v : UInt8) :=
  x.start.edit (Writers.start x.db) (update x v) (copy x v)

theorem copyEdit (x : State) (v : UInt8)
    (old : x.current.user.data = pair 40) (oldRoot : x.current.user.root = root 0)
    (pool : x.disk.arena.pool = [Pages.page 1]) :
    Mutation db x.start (update x v) (attempt x v) := by
  have grant : Buddy.Grant x.start.disk.arena 1 [] := by
    change Buddy.Prepare _ x.disk.arena.pool _
    rw [pool]
    exact .reorder (.refl _)
  refine .update [3] (some [v]) (some [40]) x.current.user.root (root 1) (pair v) none
    (w := Writers.start x.db) (j := copy x v) rfl
    (.snoc (.snoc .nil (.defer 0 (Ledger.disposition _ _))) (.issue 1 (data v) [] grant
      ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩)) ?_ ?_
  · rw [oldRoot]; rfl
  refine ⟨?_, leaf (s := (copy x v).disk.arena.store) (p := 1) (v := v) rfl⟩
  change Update x.current.user.data _ _ _ _
  rw [old]
  exact update_at_gap [3] [] single.entries (some [40]) (some [v]) gap
    (pair 40).sorted (pair v).sorted

theorem copying (x : State) (v : UInt8) (free : Writers.canStart x.db)
    (old : x.current.user.data = pair 40) (oldRoot : x.current.user.root = root 0)
    (pool : x.disk.arena.pool = [Pages.page 1]) :
    History db x [.start, .change (update x v)] (attempt x v) :=
  .snoc (.snoc .nil (.start free)) (.change (copyEdit x v old oldRoot pool))

def privateCopy := attempt published 44
def snapshot : Snapshot Map := ⟨1, root 0, pair 40⟩
def transaction : Handle := ⟨0, .transaction⟩
def table : Handle := ⟨1, .table⟩
def iter : Handle := ⟨2, .ownedRange⟩
def reg (hs : List Handle) : Registration Map := ⟨snapshot, hs⟩

def attach (x : State) (hs : List Handle) (k : Kind) :=
  x.readers (x.db.readers.attach 0 (reg hs) k)

def drop (x : State) (hs : List Handle) (h : Handle) :=
  x.readers (x.db.readers.release 0 (reg hs) h)

def opened := attach privateCopy.acquire [transaction] .table
def retained := attach opened [table, transaction] .ownedRange
def dependentOnly := drop retained [iter, table, transaction] transaction
def key : Handle := ⟨3, .value⟩
def value : Handle := ⟨4, .value⟩
def pairRead := dependentOnly.collect 0 (reg [iter, table]) (.row false)
def firstRow : Take := .row .unbounded .unbounded false [] false ([3], [40])
def allRows : Query := .scan .unbounded .unbounded false
def oldRows := (pair 40).entries

theorem firstScan : db.read dependentOnly.store snapshot.root allRows (.rows oldRows) :=
  Maps.observed (dir := dir) (r := root 0) (m := pair 40)
    (leaf (s := dependentOnly.store) (p := 0) (v := 40) rfl) rfl allRows

theorem tookPair : Step db dependentOnly (.read (.owned 0 iter firstRow)) pairRead :=
  .read (.owned iter firstRow (g := reg [iter, table]) rfl (.head _) rfl
    ⟨oldRows, firstScan, rfl⟩)

def cancel := Writers.End.cancel .implicitDrop .clean
def aborted :=
  discard pairRead (draft published 44) cancel (rollback pairRead.work .clean)

def opening := create ++ [.start, .change (update published 44)]
def holding : List (Event Map) :=
  [.read (.attach 0 transaction table), .read (.attach 0 table iter),
   .read (.drop 0 transaction)]
def abortEvent := Event.finish (draft published 44) cancel

theorem openingOk : History db first opening privateCopy :=
  created.append (copying _ _ ⟨rfl, rfl, by unfold fits; decide, rfl⟩ rfl rfl rfl)

theorem tableOpen : History db privateCopy.acquire
    [.read (.attach 0 transaction table)] opened :=
  .snoc .nil (.read (.attach transaction .table (g := reg [transaction])
    rfl (.head _) True.intro rfl))

theorem rangeOpen : Reading db opened (.attach 0 table iter) retained :=
  .attach table .ownedRange (i := 0)
    (g := reg [table, transaction]) rfl (.head _) True.intro True.intro

theorem closeParent : History db retained [.read (.drop 0 transaction)] dependentOnly :=
  .snoc .nil (.read (.drop transaction (g := reg [iter, table, transaction])
    (i := 0) rfl (.tail _ (.tail _ (.head _)))))

theorem holdingOk : History db privateCopy.acquire holding dependentOnly :=
  (tableOpen.snoc (.read rangeOpen)).append closeParent

theorem rolledBack : Step db pairRead abortEvent aborted :=
  .finish (.cancel (x := pairRead) (w := draft published 44)
    (j := pairRead.work) .implicitDrop .clean rfl True.intro .nil)

-- A fresh writer can take either kind of savepoint. Opening the
-- existing table, even just to read 40, closes that opportunity.
def saved (persistent : Bool) :=
  published.start.savepoints
    (published.tracker.saves.add published.current.user persistent)

theorem saveBeforeOpen (persistent : Bool) :
    History db first (create ++ [.start, .admin]) (saved persistent) ∧
    History db first (create ++ [.start, .admin]) published.start.opened ∧
    History db first (create ++ [.start, .inspect 2 (.point [3]) (.point (some [40]))])
      published.start.opened ∧
    ¬Admin db published.start.opened (saved persistent).opened := by
  have start := created.snoc (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩)
  have view := draftLaw.2 _ db _ _ _ (Maps.laws dir ord) init start
    (Writers.start published.db) rfl
  have read := (view.2 (.point [3]) (.point (some [40]))).mpr ⟨rfl, rfl⟩
  refine ⟨start.snoc (.admin (.save persistent (w := Writers.start published.db)
    rfl rfl)), start.snoc (.admin (.openTable (w := Writers.start published.db)
      rfl rfl)), start.snoc read, ?_⟩
  intro step
  have blocked := draftLaw.1.2 _ db _ [.admin] _
    (.snoc .nil (.admin step)) rfl (by simp [Within])
  cases blocked.2

-- Point and range on the pending tree already see 44. The reader
-- opened between those queries still returns 40 through its owned
-- iterator, even after the parent transaction is gone.
def divergent : List (Event Map) :=
  opening ++ [.inspect 2 (.point [3]) (.point (some [44])), .read (.begin 0)] ++
    holding ++ [.inspect 2 allRows (.rows (pair 44).entries),
      .read (.owned 0 iter firstRow), abortEvent]

theorem privateReads :
    History db first divergent aborted ∧
    Log.correct db (Log.fromWorld db.table first) divergent ∧
    aborted.current.user = snapshot ∧ aborted.store 1 = none := by
  have drafts := draftLaw.2 _ db _ _ _ (Maps.laws dir ord) init openingOk
    (draft published 44) rfl
  have point := (drafts.2 (.point [3]) (.point (some [44]))).mpr ⟨rfl, rfl⟩
  have through := ((openingOk.snoc point).snoc (.read .begin)).append holdingOk
  have later := draftLaw.2 _ db _ _ _ (Maps.laws dir ord) init through
    (draft published 44) rfl
  have scan := (later.2 allRows (.rows (pair 44).entries)).mpr ⟨rfl, rfl⟩
  have path := ((through.snoc scan).snoc tookPair).snoc rolledBack
  exact ⟨path, (path.verify (Maps.laws dir ord) init).2.2.1, rfl, rfl⟩

def second := attempt aborted 50
def staged := draft aborted 50
def flushed := second.flushed staged (root 1) second.work
def out := Writers.finishData staged (root 1) second.work.ledger.members

theorem stageOk :
    DataFlush db second staged (root 1) (some (root 1)) second.work :=
  ⟨rfl, (fun h => by cases h), .nil, ⟨_, rfl, rfl⟩, rfl,
    leaf (p := 1) (v := 50) rfl⟩

def save := flush second.work (fun p => p == 0)
def durable := install flushed out (.normal .immediate) save false

-- Retire the original page. Both the rollback outcome and the
-- still-live old registration are inputs to the second publication.
theorem writes : Prepared db flushed out (.normal .immediate) save := by
  refine ⟨(fun h => by cases h), rfl, .nil, (fun h => by cases h), ?_,
    ⟨rfl, fun _ h => False.elim (vacant h)⟩, ?_,
    (fun h => by cases h), ?_, (fun h => by cases h), rfl⟩
  · intro p reachable
    have eq := only (s := second.store) (p := 1) (v := 50) rfl reachable
    subst p
    exact .inl ⟨.head _, rfl, rfl⟩
  · intro p released
    have eq : p = 0 := eq_of_beq released
    subst p
    exact .inl ⟨⟨.data, 1, none, false⟩, rfl, rfl, Nat.le_refl _, fun _ h => by cases h⟩
  · intro _
    exact onlyData (fun _ h => eq_of_beq h) rfl rfl

def replacement : List (Event Map) :=
  [abortEvent, .start, .change (update aborted 50),
   .finish out (.installed .immediate false)]

theorem replaced : History db pairRead replacement durable := by
  have cancelled : History db pairRead [abortEvent] aborted :=
    .snoc .nil rolledBack
  have swapped := copying aborted 50 ⟨rfl, rfl, by unfold fits; decide, rfl⟩ rfl rfl rfl
  exact (cancelled.append swapped).snoc
    (.finish (.flush stageOk (.inl rfl) (.installed .immediate save false
      (w := out) rfl (fun h => by cases h) (.done writes))))

end MVCC.Isolation.Schedule
