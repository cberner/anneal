-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Readers
import WriterCode
import CommitCode
import FinishCode
import Publication
import FlushCode

namespace MVCC

-- Projection to one table with a fixed key order. The client supplies
-- M3's comparison-equivalence, lookup, directory-to-table relation,
-- update and relocation obligations. Savepoint restore requires the
-- exact saved version and authorization by the savepoint protocol.
abbrev Blob := List UInt8

structure Table (Map : Type) where
  same : Blob → Blob → Bool
  lookup : Map → Blob → Option Blob

structure Patch where
  key : Blob
  value : Option Blob
  previous : Option Blob

inductive Edit (Map : Type) where
  | update (key : Blob) (value previous : Option Blob)
  | bulk (ops : List Patch)
  | relocate
  | restore (saved : Snapshot Map)

-- Page identities are normalized PageNumbers in the database. The
-- allocator supplies the complete post-edit ledger of pages still
-- owned by this writer. The ledger need not grow monotonically.
-- The user root names the physical directory, including during
-- private edits. A pending table root resides in the open table or
-- in pending_table_updates. Closing and reopening move it between
-- those locations without changing this projection. some none is a
-- pending empty table, distinct from no pending update.
structure Change (Map : Type) where
  edit : Edit Map
  root : Root
  data : Map
  system : Root
  allocated : List Nat
  pending : Option Root

structure Draft (Map : Type) where
  version : Version Map
  allocated : List Nat
  pending : Option Root

-- Living Arc owners outside the terminating transaction. Rust's
-- borrow rules require ordinary borrowers to finish before their
-- parent. Forgetting a table bypasses Drop and leaves it in open_tables.
-- Forgetting only a range retains the slot even after the table closes.
inductive Leak where
  | clear
  | dependent
  | openTable

def Leak.add (old : Leak) (table : Bool) :=
  match old, table with
  | .openTable, _ | _, true => Leak.openTable
  | _, false => .dependent

structure Database (Map : Type) where
  header : Header Map
  clock : Nat
  readers : Readers Map
  writer : Option (Draft Map)
  invalid : Bool
  repair : Bool
  leak : Leak

variable {Map : Type}

def fresh (db : Database Map) :=
  max db.clock (latest db.header).user.id + 1

def fits (n : Nat) := n < 18446744073709551616

def initialDB (empty : Map) : Database Map :=
  ⟨initial empty, 0, Readers.empty, none, false, false, .clear⟩

namespace Writers
open Flow

def start (db : Database Map) : Draft Map :=
  let old := latest db.header
  ⟨⟨{ old.user with id := fresh db }, old.system⟩, [], none⟩

-- Interpret the three field reads and the maximum feeding increment.
-- All getters use the same header. The mutex and writer slot exclude
-- an intervening publication. Spec.Issues checks the last addition.
def readDraft (db : Database Map) : Option (Draft Map) :=
  match (trace StartMir.committedId [0]).bind List.getLast?,
        (trace StartMir.dataRoot []).bind List.getLast?,
        (trace StartMir.systemRoot []).bind List.getLast?,
        events StartMir.issue [1] [7, 10] with
  | some (.returned (.op "core::prelude::v1::Ok" [.field (.result 8) 3])),
    some (.returned (.field (.result 3) 1)),
    some (.returned (.field (.result 3) 2)),
    some [.call 7 _ [.field (.result 5) 4, .input 2],
          .store (.field (.result 8) 4) (.result 7),
          .call 10 _ [.field (.result 9) 4],
          .store (.field (.result 11) 5) (.op _ [.result 10]),
          .returned (.result 10)] =>
    (load db.header).map fun v =>
      let n := max db.clock v.user.id + 1
      ⟨⟨⟨n, v.user.root, v.user.data⟩, v.system⟩, [], none⟩
  | _, _, _, _ => none

-- The private epilogue continues under the current slot. Only an
-- external writer has to acquire it again.
def continuable (db : Database Map) :=
  db.writer = none ∧ db.invalid = false ∧ fits (fresh db)

def canStart (db : Database Map) :=
  db.writer = none ∧ db.invalid = false ∧ fits (fresh db) ∧ db.leak = .clear

def occupied (db : Database Map) :=
  match db.writer, db.leak with
  | none, .clear => false
  | _, _ => true

-- Observe the busy branch of try_take_write_slot. The tracker is
-- Free after the checked finalizer only on the final Arc drop.
def trySlot (db : Database Map) : Option Bool :=
  let result := (trace StartMir.tryTake [Slots.bit (occupied db)]).bind List.getLast?
  match result with
  | some (.returned (.lit 0)) => some false
  | some (.returned (.lit 1)) => some true
  | _ => none

-- Each operation is one local transition. The environment supplies
-- successful locks and storage checks for a successful start. A busy
-- writer cannot acquire the slot again. Initialization errors before
-- issuing an id leave the clock alone. Later failure can consume it.
def openWriter (db : Database Map) :=
  { db with clock := fresh db, writer := some (start db) }

def failedStart (db : Database Map) (issued : Bool) : Database Map :=
  if issued then { db with clock := fresh db } else db

def advance (w : Draft Map) (c : Change Map) : Draft Map :=
  ⟨⟨⟨w.version.user.id, c.root, c.data⟩, c.system⟩, c.allocated, c.pending⟩

-- During flush, finalizing the table checksums and inserting a
-- directory record can replace the user root and allocate pages.
-- Neither operation changes the writer ID or logical contents.
def finishData (w : Draft Map) (root : Root) (pages : List Nat) : Draft Map :=
  ⟨⟨{ w.version.user with root := root }, w.version.system⟩, pages, none⟩

def edit (db : Database Map) (w : Draft Map) (c : Change Map) :=
  { db with writer := some (advance w c) }

-- A single retain, rename or table deletion can affect many keys.
-- Factor its logical effect into single-key updates in order. The
-- intermediate maps do not require intermediate *physical* roots.
inductive Series (t : Table Map) : Map → List Patch → Map → Prop where
  | nil (m) : Series t m [] m
  | cons {m n z k v old ps}
      (first : old = t.lookup m k ∧
        ∀ q, t.lookup n q = if t.same q k then v else t.lookup m q)
      (rest : Series t n ps z) : Series t m (⟨k, v, old⟩ :: ps) z

def Correct (t : Table Map) (before : Map) (c : Change Map) : Prop :=
  match c.edit with
  | .update key value previous =>
    previous = t.lookup before key ∧
    ∀ q, t.lookup c.data q =
      if t.same q key then value else t.lookup before q
  | .bulk ps => Series t before ps c.data
  | .relocate => c.data = before
  | .restore s => c.data = s.data ∧ c.root = s.root ∧ c.pending = none

abbrev View := Blob → Option Blob

def applyAll (t : Table Map) (m : View) : List Patch → View
  | [] => m
  | p :: ps => applyAll t (fun q => if t.same q p.key then p.value else m q) ps

def applyEdit (t : Table Map) (m : View) : Edit Map → View
  | .update k v _ => fun q => if t.same q k then v else m q
  | .bulk ps => applyAll t m ps
  | .relocate => m
  | .restore s => t.lookup s.data

-- Express the result independently of the proposed roots or new
-- data in the changes. A later edit sees earlier private bindings.
def replay (t : Table Map) (m : View) : List (Change Map) → View
  | [] => m
  | c :: cs => replay t (applyEdit t m c.edit) cs

def WellFormed (t : Table Map) (m : Map) : List (Change Map) → Prop
  | [] => True
  | c :: cs => Correct t m c ∧ WellFormed t c.data cs

def build (w : Draft Map) : List (Change Map) → Draft Map
  | [] => w
  | c :: cs => build (advance w c) cs

inductive Cause where
  | explicitAbort
  | implicitDrop
  | poisoned

inductive Rollback where
  | clean
  | ioError
  | growthError

-- Local visibility and the return value are independent. In particular
-- do not interpret Err as abort. A successful epilogue installs another
-- non-durable version. Its subsequent registration can itself fail.
inductive End where
  | cancel (why : Cause) (result : Rollback)
  | storageDrop
  | panicDrop
  | before (mode : Durability)
  | installed (mode : Durability) (lateError : Bool)
  | epilogue (system : Root) (lateError : Bool)

def extra (v : Version Map) (system : Root) : Version Map :=
  ⟨{ v.user with id := v.user.id + 1 }, system⟩

-- Use the actual headers of the two calls, never a freshly allocated
-- per-commit state. A private, partially flushed version is unreachable
-- from the reader API until the stores checked by Publication.
def evolve (h : Header Map) (w : Draft Map) : End → Header Map
  | .installed mode _ => publish h w.version mode
  | .epilogue system _ =>
    publish (publish h w.version .immediate) (extra w.version system) .deferred
  | _ => h

-- Local header effects of the actual publication paths. A pre-call
-- failure (e.g. checking a table) has the identity effect, as does
-- every failed memory call. Errors after a successful memory call
-- must retain its effects, even when the latch is still armed.
def runMemory (h : Header Map) (w : Draft Map) (failure : Publication.Error)
    (shrink : Option Bool) (two shrunk : Bool) : End → Option (Header Map)
  | .before .immediate =>
    Publication.execute h w.version (Publication.failedEvents failure two)
  | .before .deferred =>
    Publication.execute h w.version (trace PublishMir.barrier [1])
  | .installed .deferred _ =>
    Publication.execute h w.version (trace PublishMir.barrier [0])
  | .installed .immediate _ =>
    Publication.execute h w.version (Publication.durableEvents shrink two shrunk)
  | .epilogue system _ =>
    (Publication.execute h w.version
      (Publication.durableEvents shrink two shrunk)).bind fun next =>
        Publication.execute next (extra w.version system)
          (trace PublishMir.barrier [0])
  | _ => some h

def invalidate : End → Bool
  | .before _ => true
  | .installed _ failed | .epilogue _ failed => failed
  | _ => false

def mustRepair : End → Bool
  | .cancel _ .ioError | .cancel _ .growthError | .panicDrop => true
  | _ => false

def finish (db : Database Map) (w : Draft Map) (e : End) : Database Map :=
  let h := evolve db.header w e
  let clock := match e with
    | .epilogue _ _ => w.version.user.id + 1
    | _ => db.clock
  ⟨h, clock, db.readers, none, db.invalid || invalidate e,
   db.repair || mustRepair e, db.leak⟩

-- Only a drain releases allocations through rollback_all. On the
-- early storage or panic paths we give *no* permission to reuse them.
-- The panic arm describes the guard code, without modeling unwinding
-- or continued execution after a process abort.
def returnedPages (w : Draft Map) : End → Option (List Nat)
  | .cancel _ .clean | .cancel _ .growthError => FinishCode.drain w.allocated
  | _ => some []

def writes (e : End) : Bool :=
  match e with
  | .installed _ _ | .epilogue _ _ => true
  | _ => false

def Issued (db : Database Map) (w : Draft Map) :=
  db.writer = some w ∧ w.version.user.id = db.clock ∧
  (latest db.header).user.id < db.clock ∧ fits db.clock ∧ db.invalid = false

def Opened (db : Database Map) :=
  let d := openWriter db
  let w := start db
  let v := latest db.header
  Issued d w ∧ db.clock < d.clock ∧ d.header = db.header ∧
  d.readers = db.readers ∧ w.allocated = [] ∧ w.version.user.root = v.user.root ∧
  w.version.user.data = v.user.data ∧ w.version.system = v.system ∧
  Readers.acquire d.readers d.header = some (Readers.install db.readers v.user)

def Private (db : Database Map) (w : Draft Map) (c : Change Map) :=
  let d := edit db w c
  Issued d (advance w c) ∧ d.header = db.header ∧ d.readers = db.readers ∧
  Readers.acquire d.readers d.header =
    some (Readers.install db.readers (latest db.header).user)

def Finished (db d : Database Map) :=
  d.writer = none ∧ d.leak = db.leak ∧
  (db.leak = .clear → occupied d = false ∧ trySlot d = some true) ∧
  (db.leak ≠ .clear → occupied d = true ∧ trySlot d = some false ∧ ¬canStart d)

def Transition (db : Database Map) (w : Draft Map) (e : End) :=
  let d := finish db w e
  let h := d.header
  let v := w.version
  Finished db d ∧ d.readers = db.readers ∧ Readers.Keeps db.readers d.readers ∧
  Readers.acquire d.readers h =
    some (Readers.install db.readers (latest h).user) ∧
  (invalidate e = true → ¬canStart d) ∧
  (match e with
   | .cancel _ .clean =>
     returnedPages w e = some w.allocated ∧ d.repair = db.repair
   | .cancel _ .growthError =>
     returnedPages w e = some w.allocated ∧ d.repair = true
   | .cancel _ .ioError | .panicDrop =>
     returnedPages w e = some [] ∧ d.repair = true
   | _ => returnedPages w e = some []) ∧
  match e with
  | .installed .deferred _ =>
    latest h = v ∧ durable h = durable db.header ∧ h.pending = true ∧
      h.primary = db.header.primary ∧ d.clock = db.clock
  | .installed .immediate _ =>
    latest h = v ∧ durable h = v ∧ h.pending = false ∧
      h.primary = !db.header.primary ∧ d.clock = db.clock
  | .epilogue system _ =>
    latest h = extra v system ∧ durable h = v ∧ h.pending = true ∧
      h.primary = !db.header.primary ∧ d.clock = v.user.id + 1
  | _ => h = db.header ∧ d.clock = db.clock

def Batch (t : Table Map) (db : Database Map) (cs : List (Change Map)) :=
  let w := build (start db) cs
  let state := { openWriter db with writer := some w }
  let old := latest db.header
  w.version.user.id = fresh db ∧
  (∀ q, t.lookup w.version.user.data q = replay t (t.lookup old.user.data) cs q) ∧
  Readers.acquire state.readers state.header =
    some (Readers.install db.readers old.user) ∧
  (∀ current, FlushCode.reopened current w.pending = some (w.pending.getD current)) ∧
  ∀ root pages e,
    let flushed := finishData w root pages
    let next := finish state flushed e
    let now := latest next.header
    Readers.Keeps db.readers next.readers ∧
    if writes e then
      now.user.root = root ∧
      ∀ q, t.lookup now.user.data q = replay t (t.lookup old.user.data) cs q
    else next.header = db.header

def Law :=
  ∀ (Map : Type) (db : Database Map),
    readDraft db = some (start db) ∧
    (∀ w err policy two shrunk e, (shrunk = true → Option.isSome policy = true) →
      runMemory db.header w err policy two shrunk e =
        some (finish db w e).header) ∧
    (canStart db → Opened db) ∧
    (∀ b, (failedStart db b).header = db.header ∧
      (failedStart db b).readers = db.readers) ∧
    (∀ w, Issued db w → ¬canStart db ∧ ∀ c, Private db w c) ∧
    (∀ w e, Transition db w e) ∧
    ∀ t cs, WellFormed t (latest db.header).user.data cs → Batch t db cs

end Writers
end MVCC
