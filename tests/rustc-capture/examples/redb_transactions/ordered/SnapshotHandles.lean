-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SnapshotDatabase
import PageCarry
import LiveDriver

namespace MVCC.SnapshotHandles
open Reclaim Isolation PublicMap SnapshotPages SnapshotDatabase
open GuardOps (State)
open SnapshotSchedule (file)
open PublicDriver (Invoke Run)
open RangeLog (blank put)
open PublicSnapshot (Acquisition Survives)

def tx : Handle := ⟨0, .transaction⟩
def tbl : Handle := ⟨1, .table⟩
def iter : Handle := ⟨2, .ownedRange⟩
def rootOwner : Registration Rows := ⟨rows, [tx]⟩
def opened : Registration Rows := ⟨rows, [tbl, tx]⟩
def reading : Registration Rows := ⟨rows, [iter, tbl, tx]⟩
def alone : Registration Rows := ⟨rows, [iter]⟩

noncomputable def readTable := world.acquire.readers
  (world.acquire.db.readers.attach 0 rootOwner .table)
noncomputable def scan := readTable.readers (readTable.db.readers.attach 0 opened .ownedRange)
noncomputable def noTx := scan.readers (scan.db.readers.release 0 reading tx)
noncomputable def scanning := noTx.readers
  (noTx.db.readers.release 0 ⟨rows, [iter, tbl]⟩ tbl)

def getLog : PublicIsolation.Steps := [.client (.read (.attach 0 tx tbl))]
def scanLog : PublicIsolation.Steps := getLog ++ [
  .client (.read (.attach 0 tbl iter)), .client (.read (.drop 0 tx)),
  .client (.read (.drop 0 tbl))]

def bounds : RangeLog.Span := ⟨.unbounded, .unbounded, false⟩
def position := RangeLog.fresh .ownedRange bounds
def cursor := put blank 0 iter.name (some position)
def running := put (put cursor 0 tx.name none) 0 tbl.name none
def tableOnly := put blank 0 tx.name none

theorem attached (start : Acquisition file world service blank) :
    Survives file world service getLog readTable service tbl rows blank blank := by
  obtain ⟨_, _, _, _, _, _, every, _⟩ := start.2.2
  have openTx : Survives file world service [] world.acquire service tx rows blank blank :=
    ⟨.nil, ⟨rootOwner, rfl, .head _, rfl⟩⟩
  have found := ((every _ _ _ _ _ _ openTx).answers.1 (some table)).mpr resolved.symm
  have op : Invoke file world.acquire service (.client (.read (.attach 0 tx tbl)))
      readTable service :=
    .read (.attach (g := rootOwner) tx .table rfl (.head _) trivial ⟨table, found⟩)
  exact ⟨.snoc .nil op (.quiet (by intro h; rcases h with eq | eq <;> cases eq)), ⟨opened, rfl, .head _, rfl⟩⟩

theorem range (start : Acquisition file world service blank) :
    Survives file world service scanLog scanning service iter rows blank running := by
  have openIt : Invoke file readTable service (.client (.read (.attach 0 tbl iter)))
      scan service :=
    .read (.attach (g := opened) tbl .ownedRange rfl (.head _) trivial trivial)
  have release : Invoke file scan service (.client (.read (.drop 0 tx))) noTx service :=
    .read (.drop (g := reading) tx rfl (.tail _ (.tail _ (.head _))))
  have releaseTable : Invoke file noTx service (.client (.read (.drop 0 tbl))) scanning service :=
    .read (.drop (g := ⟨rows, [iter, tbl]⟩) tbl rfl (.tail _ (.head _)))
  have begin : RangeLog.Tick blank (.read (.attach 0 tbl iter)) cursor :=
    .openRange bounds rfl (.inr rfl) trivial trivial
  exact ⟨(((attached start).1.snoc openIt begin).snoc release .drop).snoc releaseTable .drop,
    ⟨alone, rfl, .head _, rfl⟩⟩

noncomputable def first := Writers.start scanning.db
noncomputable def cancel := Driver.rolled scanning.start first scanning.start.work
  SnapshotSchedule.abort
noncomputable def backLog :=
  scanLog ++ [.client .start, .cancel first SnapshotSchedule.abort]

theorem aborted (start : Acquisition file world service blank) :
    Survives file world service backLog cancel service iter rows blank running := by
  have openedWriter : Invoke file scanning service (.client .start) scanning.start
      (PhysicalDriver.newWriter service) :=
    .start ⟨rfl, rfl, by unfold fits; decide, rfl⟩
  have unwind : Invoke file scanning.start (PhysicalDriver.newWriter service)
      (.cancel first SnapshotSchedule.abort) cancel service :=
    .cancel (.stop (w := first) (j := scanning.start.work)
      (alloc := (PhysicalDriver.newWriter service).alloc) (order := [])
      SnapshotSchedule.abort rfl .nil ⟨.refl _, by exact ⟨_, .nil, ⟨rfl, rfl⟩, rfl⟩⟩)
  exact ⟨((range start).1.snoc openedWriter (.quiet trivial)).snoc unwind (.quiet trivial),
    ⟨alone, rfl, .head _, rfl⟩⟩

-- On the other continuation only the table survives the read
-- transaction. Commit a new header without modifying its tree.
noncomputable def kept := readTable.readers (readTable.db.readers.release 0 opened tx)
noncomputable def writer := Writers.start kept.db
noncomputable def written := Writers.finishData writer directory []
noncomputable def flushed := kept.start.flushed writer directory kept.start.work
def writing := PhysicalDriver.newWriter service
def shut := NativePrepare.shut writing.alloc writing
noncomputable def index : FlushPages.Index :=
  ⟨some ⟨root, [], contents⟩, some ⟨leaf, [], data⟩, []⟩
noncomputable def rawBatch :=
  { Schedule.flush kept.start.work (fun _ => false) with present := QueueIndex.present [] }
noncomputable def batch := index.label rawBatch
noncomputable def next := install flushed written (.normal .deferred) batch false
def delivered := DirectDrain.hand shut 1 (.normal .deferred) []
noncomputable def events :=
  getLog ++ [.client (.read (.drop 0 tx)), .client .start,
    .commit (batch.close written) false (.barrier batch.stored (.register .done))]

theorem notRetired (p : Nat) (a : Allocation) (h : flushed.disk.journal p = some a) :
    a.retired = none := by
  change (pages p).map (fun _ => Allocation.mk .data 0 none false) = some a at h
  cases e : pages p with
  | none => rw [e] at h; cases h
  | some _ => rw [e] at h; cases Option.some.inj h; rfl

noncomputable def slot := (api file).resolve pages directory

theorem full :
    ∃ log, FlushPages.Batch file flushed written shut (slot.getD none) .deferred index rawBatch shut log := by
  have source : QueueJournal.Source flushed.now (batch.plan flushed (.normal .deferred))
      batch.finalWork.disk ⟨[], []⟩ [] :=
    ⟨rfl, (fun _ => rfl), (fun _ h => by cases h), (fun _ h => by cases h),
      fun _ => ⟨(fun h => by cases h), fun h => False.elim (Nat.lt_irrefl _ h.1)⟩⟩
  have views : FlushPages.Loaded file flushed written (slot.getD none) index := by
    rw [slot, resolved]
    refine ⟨⟨0, stored⟩, ⟨0, held⟩, ?_⟩
    intro role p other
    have absent : False := by
      induction other with
      | extra _ _ bad => cases bad
      | sibling fromRoot atPage leafTo different =>
        have pos := (edge (location fromRoot) atPage (.inr (.inl ⟨rfl, rfl, leafTo⟩))).2
        exact different ⟨⟨1, 0, 2⟩, rfl, pos.symm⟩
      | child _ _ _ ih => exact ih
    exact False.elim absent
  have scanned : NativePrepare.Scanned flushed .deferred shut none batch :=
    ⟨⟨[], [], []⟩, [], [], ⟨[], []⟩, ⟨[], []⟩, ⟨[], [], shut.pending⟩,
      SnapshotSchedule.noRows _ notRetired, rfl, rfl, rfl⟩
  obtain ⟨log, swept⟩ := SweepRecords.checked scanned
  exact ⟨log, views, rfl, swept,
    ⟨_, shut, .start [] rfl, rfl, .nil⟩, ⟨rfl, fun _ h => False.elim (vacant h)⟩,
    .deferred ⟨[], []⟩ [] rfl source rfl rfl⟩

theorem prepared (start : Acquisition file world service blank) :
    Run file world.acquire service (getLog ++ [.client (.read (.drop 0 tx)), .client .start])
      kept.start writing blank tableOnly ∧
    ∃ a, LiveDriver.Invoke file kept.start writing next delivered
      (.deferred a (.register .done)) ∧
      Invoke file kept.start writing
        (.commit (batch.close written) false (.barrier batch.stored (.register .done)))
        next delivered := by
  have release : Invoke file readTable service (.client (.read (.drop 0 tx))) kept service :=
    .read (.drop (g := opened) tx rfl (.tail _ (.head _)))
  have beginWriter : Invoke file kept service (.client .start) kept.start writing :=
    .start ⟨rfl, rfl, by unfold fits; decide, rfl⟩
  have flush : WriteDirectory.Call file kept.start writer writing directory
      ((api file).resolve pages directory) kept.start.work writing.alloc [] :=
    .close (r := directory) (i := kept.start.work) (set := []) 0 rfl
      (fun h => by cases h) (.skip (.inl rfl)) .nil rfl (.refl _)
  have opened := ((attached start).1.snoc release .drop).snoc beginWriter (.quiet trivial)
  obtain ⟨sweep, checked⟩ := full
  obtain ⟨calls, log⟩ := DeferredCalls.available ⟨[], []⟩ false false batch.stored (.register .done)
  let a : DeferredLive.Input :=
    ⟨⟨writer, directory, slot, kept.start.work, writing.alloc, [], index, rawBatch, shut, sweep⟩,
      false, calls⟩
  have seen := DeferredCalls.seen log
  have run : DeferredLive.Legal file kept.start writing a delivered := by
    refine ⟨flush, fun _ => ⟨rfl, rfl⟩, checked, ⟨_, log⟩, ?_⟩
    rw [DeferredLive.Input.handoff, show a.stack = calls from rfl, seen.decoded]
    exact ⟨(fun _ h => by cases h), .done⟩
  have saved : DraftPages.Saved file kept.start directory slot kept.start.work :=
    DraftPages.initial file kept.start.work directory
  exact ⟨opened, a, ⟨run, seen.decoded, rfl⟩, DeferredLive.dispatch (a := a) saved run seen⟩

theorem committed (start : Acquisition file world service blank) :
    Survives file world service events next delivered tbl rows blank tableOnly := by
  obtain ⟨opened, _, _, call⟩ := prepared start
  exact ⟨opened.snoc call (.quiet trivial),
    ⟨⟨rows, [tbl]⟩, rfl, .head _, rfl⟩⟩

end MVCC.SnapshotHandles
