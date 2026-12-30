-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicSnapshotProof
import DeferredLiveProof

namespace MVCC.SnapshotSchedule
open Reclaim Isolation PublicMap
open GuardOps (State)
open PublicDriver (Invoke Run)
open RangeLog (blank)
open PublicSnapshot (Survives beginRead)
open PhysicalDriver.Client (bits pool vacant lists)

def file : File := ⟨4096, [84], fun _ _ _ _ _ => False, fun _ _ _ => False⟩

theorem disk : Start file pool bits :=
  ⟨by decide, .cons (fun _ h => by cases h) .nil, lists⟩

def empty : State := World.empty [] pool
def opened := empty.acquire
def active := opened.start
def service := PhysicalDriver.newWriter vacant
def first := Writers.start opened.db
def write := Writers.finishData first none []
def flushed := active.flushed first none active.work
def shut := NativePrepare.shut service.alloc service
def index : FlushPages.Index := ⟨none, none, []⟩
def rawBatch := { Schedule.flush active.work (fun _ => false) with present := QueueIndex.present [] }
def batch := index.label rawBatch
def published (error : Bool) := install flushed write (.normal .deferred) batch error
def final := DirectDrain.hand shut 1 (.normal .deferred) []

theorem newWriter : Invoke file opened vacant (.client .start) active service :=
  .start ⟨rfl, rfl, by unfold fits; decide, rfl⟩

theorem noRows {x : State} (m : Durability)
    (noneRetired : ∀ p a, x.disk.journal p = some a → a.retired = none) :
    QueueIndex.Loaded x m ⟨[], [], []⟩ [] [] := by
  have absent (family : Family) : QueueIndex.Matches x m family [] := by
    refine ⟨rfl, ?_⟩
    intro p
    cases eq : QueueIndex.expected x m family p with
    | none => rfl
    | some k =>
      let ⟨a, _, entry, _, retired, _⟩ := (QueueIndex.membership _ _ _ _ _).mp eq
      rw [noneRetired p a entry] at retired
      cases retired
  exact ⟨by cases m <;> rfl, rfl, absent _, absent _⟩

theorem close :
    WriteDirectory.Call file active first service none none active.work service.alloc [] :=
  .close (r := none) (i := active.work) (set := []) 0 rfl
    (fun h => by cases h) (.skip (.inl rfl)) .nil rfl (.refl _)

theorem full :
    ∃ log, FlushPages.Batch file flushed write shut none .deferred index rawBatch shut log := by
  have source : QueueJournal.Source flushed.now (batch.plan flushed (.normal .deferred))
      batch.finalWork.disk ⟨[], []⟩ [] :=
    ⟨rfl, (fun _ => rfl), (fun _ h => by cases h), (fun _ h => by cases h),
      fun _ => ⟨(fun h => by cases h), fun h => False.elim (Nat.lt_irrefl _ h.1)⟩⟩
  have views : FlushPages.Loaded file flushed write none index :=
    ⟨⟨0, trivial, rfl⟩, ⟨0, trivial, rfl⟩, fun _ _ other =>
      False.elim (Isolation.vacant other.reach)⟩
  have scanned : NativePrepare.Scanned flushed .deferred shut none batch :=
    ⟨⟨[], [], []⟩, [], [], ⟨[], []⟩, ⟨[], []⟩, ⟨[], [], shut.pending⟩,
      noRows _ (fun _ _ h => by cases h), rfl, rfl, rfl⟩
  obtain ⟨log, swept⟩ := SweepRecords.checked scanned
  exact ⟨log, views, rfl, swept,
    ⟨_, shut, .start [] rfl, rfl, .nil⟩, ⟨rfl, fun _ hit => False.elim (Isolation.vacant hit)⟩,
    .deferred ⟨[], []⟩ [] rfl source rfl rfl⟩

theorem saved : DraftPages.Saved file active none none active.work :=
  ⟨fun _ hit => False.elim (Isolation.vacant hit), fun _ hit => False.elim (Isolation.vacant hit)⟩

def abort : Cancellation.Input := ⟨.explicitAbort, false, none⟩
def cancelled := Driver.rolled active first active.work abort
def abortLog : PublicIsolation.Steps := [.client .start, .cancel first abort]

theorem back : Run file opened vacant abortLog cancelled vacant blank blank :=
  .snoc (.snoc .nil newWriter (.quiet trivial)) (.cancel (.stop (w := first) (j := active.work)
    (alloc := service.alloc) (order := []) abort rfl .nil
    ⟨.refl _, by exact ⟨_, .nil, ⟨rfl, rfl⟩, rfl⟩⟩)) (.quiet trivial)

def offered := batch.close write
def lateLog : PublicIsolation.Steps :=
  [.client .start, .commit offered false (.barrier batch.stored .lookup)]
def goodLog : PublicIsolation.Steps :=
  [.client .start, .commit offered false (.barrier batch.stored (.register .done))]

def request (sweep : SweepRecords.Stack) (calls : DeferredCalls.Stack) : DeferredLive.Input :=
  ⟨⟨first, none, none, active.work, service.alloc, [], index, rawBatch, shut, sweep⟩, false, calls⟩

-- The same completed queues admit each result. The typed records
-- choose the outcome. No history constructor supplies the answer.
theorem submit (r : Outcome.Deferred) :
    ∃ sweep calls, let a := request sweep calls
      let out := match r with | .io => shut | _ => final
      DeferredLive.Legal file active service a out ∧
      DeferredCalls.decode calls = some r ∧
      Invoke file active service (a.event r) (a.world active r) out := by
  obtain ⟨sweep, checked⟩ := full
  obtain ⟨calls, logged⟩ := DeferredCalls.available ⟨[], []⟩ false false batch.stored r
  let a := request sweep calls
  let out := match r with | .io => shut | _ => final
  have result := DeferredCalls.seen logged
  have code : DeferredLive.Legal file active service a out := by
    refine ⟨close, fun _ => ⟨rfl, rfl⟩, checked, ⟨r, logged⟩, ?_⟩
    rw [DeferredLive.Input.handoff, show a.stack = calls from rfl, result.decoded]
    cases r with
    | io => rfl
    | lookup => exact ⟨(fun _ h => by cases h), .done⟩
    | register p => cases p <;> exact ⟨(fun _ h => by cases h), .done⟩
  exact ⟨sweep, calls, code, result.decoded, DeferredLive.dispatch (a := a) saved code result⟩

theorem failedLookup : Run file opened vacant lateLog (published true) final blank blank := by
  obtain ⟨_, _, _, _, op⟩ := submit .lookup
  exact .snoc (.snoc .nil newWriter (.quiet trivial)) op (.quiet trivial)

theorem registered : Run file opened vacant goodLog (published false) final blank blank := by
  obtain ⟨_, _, _, _, op⟩ := submit (.register .done)
  exact .snoc (.snoc .nil newWriter (.quiet trivial)) op (.quiet trivial)

def old := empty.current.user
def owner := empty.db.readers.first

theorem rolledBack : Survives file empty vacant abortLog cancelled vacant owner old blank blank :=
  ⟨back, ⟨⟨old, [owner]⟩, rfl, .head _, rfl⟩⟩

theorem installed : Survives file empty vacant lateLog (published true) final owner old blank blank :=
  ⟨failedLookup, ⟨⟨old, [owner]⟩, rfl, .head _, rfl⟩⟩

-- Both the success and the late error install version one. Aborting
-- discards it. The surviving registration still has version zero.
theorem results (law : PublicSnapshot.Law) :
    (published true).now = 1 ∧ (published true).db.invalid = true ∧
    (published false).now = 1 ∧ (published false).db.invalid = false ∧
    cancelled.now = 0 ∧ old.id = 0 ∧
    GuardOps.references (published true) old.id ≠ none ∧
    GuardOps.references cancelled old.id ≠ none ∧
    (∀ q a, ¬QueryCalls.Reply file (published true).store old.root q a) ∧
    PublicSnapshot.Acquisition file (published false) final blank := by
  obtain ⟨_, _, _, _, _, _, kept, compare⟩ := (law _ _ _ _ _ _ blank disk .nil).2.2.2
  have saved := (kept _ _ _ _ _ _ installed).held.safe
  have prior := (kept _ _ _ _ _ _ rolledBack).held.safe
  have absent := (compare _ _ _ _ _ _ _ _ _ _ _ _ installed rolledBack).absent rfl
  have path : Run file empty vacant (beginRead empty :: goodLog) (published false) final blank blank :=
    Run.append (.snoc .nil (law _ _ _ _ _ _ blank disk .nil).2.2.1 (.quiet trivial)) registered
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, saved.tracked, prior.tracked, absent,
    (law _ _ _ _ _ _ blank disk path).2⟩

end MVCC.SnapshotSchedule
