-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterClose
import WriterMemory
import WriterPins
import ReaderOpen

namespace MVCC.WriterNative

open Writers Outcome ReturnCode WriterMemory

variable {M : Type}

-- Observe the storage calls through the state guard. Keep the header
-- and the sequence of unlocks even when the caller propagates Err.
structure Visible (M : Type) where
  header : Header M
  unlocks : List Durability

def expose (out : WriterMemory.Result M) : Visible M := ⟨out.header, out.releases⟩

def again (v : Version M) (sweep : Sweep) (first : WriterMemory.Result M) :=
  if first.error then some (expose first) else
    match sweep with
    | .freed _ _ _ (.save system io _ _) =>
      (secondary first.header (extra v system) io).map fun second =>
        Visible.mk second.header (first.releases ++ second.releases)
    | _ => some (expose first)

def drive (h : Header M) (v : Version M) (quick : Bool) : Request → Option (Visible M)
  | .directory _ | .record | .preparation _ => some ⟨h, []⟩
  | .barrier _ result =>
    let io := match result with | .io => true | _ => false
    (secondary h v io).map expose
  | .disk e => (rejected h v e quick).map expose
  | .write cfg sweep => (primary h v cfg quick).bind (again v sweep)

def marks : End → List Durability
  | .installed m _ => [m]
  | .epilogue _ _ => [.immediate, .deferred]
  | _ => []

structure Report (M : Type) where
  caller : Outcome.Result M
  memory : Visible M
  cleanup : WriterClose.Closed

def commit (db : Database M) (w : Draft M) (created : WriterAbort.Created)
    (quick restore changed : Bool) (req : Request) :=
  let repair := policy quick db.repair
  (Outcome.run db.header w repair restore changed req).bind fun out =>
    (drive db.header w.version repair.quick req).bind fun view =>
      (WriterClose.cleanup repair.quick restore out.error created req).map
        (Report.mk out view)

def report (db : Database M) (w : Draft M) (created : WriterAbort.Created) (e : End) :=
  let d := finish db w e
  let failed := invalidate e
  Report.mk (effect db.header w e) ⟨d.header, marks e⟩
    ⟨failed, failed, WriterClose.released created e⟩

-- Other tracker entries (including the pending ancestor) may change
-- between the two opens. Use the same reader group through publication
-- and both physical acquisitions. The new reader need not see a new
-- id, and its predecessor need not have been a durable version.
def Across (db : Database M) (w : Draft M) (e : End) :=
  ∀ (prior next : ReaderCounts.Other), Readers.Valid db.readers →
    let s := (latest db.header).user
    let first := Readers.install db.readers s
    let d := finish { db with readers := first } w e
    let now := (latest d.header).user
    let both := Readers.install d.readers now
    ReaderOpen.Success db.header prior db.readers true ∧
    Transition { db with readers := first } w e ∧
    ReaderOpen.Success d.header next d.readers true ∧
    Readers.Has both db.readers.next (Readers.first db.readers) s ∧
    Readers.Has both first.next (Readers.first first) now ∧
    Readers.Keeps db.readers both

def Commits :=
  ∀ (M : Type) (db : Database M) (w : Draft M) created quick restore changed req,
    let call := commit db w created quick restore changed req
    let enabled := Enabled (policy quick db.repair) changed req
    (enabled →
      call = some (report db w created req.expected) ∧
      Transition db w req.expected ∧ Across db w req.expected) ∧
    (¬enabled → call = none)

def Law :=
  MirView.Complete ∧ MirView.Pieces ∧ WriterCalls.Law ∧ WriterMemory.Law ∧
  WriterPins.Law ∧ WriterAbort.Law ∧ WriterClose.Law ∧ Commits ∧
  ∀ (M : Type) (db : Database M) (w : Draft M) (r : Cancellation.Input),
    Across db w r.expected

end MVCC.WriterNative
