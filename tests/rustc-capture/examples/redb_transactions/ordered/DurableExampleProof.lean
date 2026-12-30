-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableExampleClient
import DurableLiveProof
import SnapshotSchedule

namespace MVCC.DurableExample
open Reclaim Isolation PublicMap SnapshotSchedule
open PhysicalDriver.Client (bits pool vacant)
open GuardOps (State)

def input (sweep : SweepRecords.Stack) : FlushCalls.Input :=
  ⟨first, none, none, active.work, service.alloc, [], index, rawBatch, shut, sweep⟩

def before := discardAfter flushed offered (.before .immediate) batch.finalWork.disk batch.processed
def primary := Driver.primary flushed write batch
def after := Driver.interrupted primary primary.work
def settled := DirectDrain.hand shut 1 (.normal .immediate) []

def outcome : Case → State
  | .disk => before
  | .later => after
  | .done => primary

def output : Case → ServiceOps.State
  | .disk => shut
  | _ => settled

theorem ready (driver : PublicDriver.Law) : PublicDriver.Ready file active service := by
  have initial := (driver file).1 _ _ disk
  have acquire : PublicDriver.Invoke file empty vacant (.client (.read (.begin 0))) opened vacant :=
    .read (.start (.build true))
  have begin := (((driver file).2 _ _ initial).1 _ _ _ acquire).2.2
  exact (((driver file).2 _ _ begin).1 _ _ _ newWriter).2.2

theorem tracked : DraftPages.Tracked file active := by
  intro w live
  change some SnapshotSchedule.first = some w at live
  cases Option.some.inj live
  exact ⟨fun _ hit => False.elim (Isolation.vacant hit),
    fun _ hit => False.elim (Isolation.vacant hit)⟩

theorem system : ∃ sweep, (input sweep).SystemBatch file active service .immediate ∧
    DurableRows.Bound flushed sweep.source sweep.data := by
  have source : QueueJournal.Source flushed.now (batch.plan flushed (.normal .immediate))
      batch.finalWork.disk ⟨[], []⟩ [] :=
    ⟨rfl, (fun _ => rfl), (fun _ h => by cases h), (fun _ h => by cases h),
      fun _ => ⟨(fun h => by cases h), fun h => False.elim (Nat.lt_irrefl _ h.1)⟩⟩
  obtain ⟨_, basis⟩ := SnapshotSchedule.full
  obtain ⟨cutoff, limit⟩ :=
    (HorizonFrames.law flushed.window (SweepRecords.phase flushed .immediate)).1
  let sweep : SweepRecords.Stack := ⟨⟨[], [], []⟩, [], [], cutoff, none⟩
  have swept : SweepRecords.Bound flushed .immediate shut none batch sweep :=
    ⟨noRows _ (fun _ _ h => by cases h), limit, trivial, ⟨[], []⟩, ⟨[], []⟩,
      ⟨[], [], shut.pending⟩, rfl, rfl, rfl⟩
  refine ⟨sweep, ?_, rfl, rfl⟩
  exact ⟨basis.loaded, rfl, swept,
    .start [] ⟨rfl, .nil, fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩⟩,
    ⟨rfl, fun _ hit => False.elim (Isolation.vacant hit)⟩,
    .durable NativePrepare.Client.request [] rfl source rfl rfl⟩

theorem table : QueueIndex.Published primary [] [] := ⟨rfl, rfl, fun _ => rfl⟩

theorem work (sweep : SweepRecords.Stack) (stack : DurableCalls.Stack) (c : Case) :
    DurableLive.Service file active ⟨input sweep, stack⟩ [] c.path (outcome c) (output c) := by
  cases c with
  | disk => exact .disk ⟨cfg, .disk2, trivial⟩
  | later =>
    exact .write (mid := settled) cfg .done (show fits (fresh primary.db) from by unfold fits; decide)
      (.interrupted (ids := []) 0 table rfl (.start [] rfl))
  | done =>
    exact .write (mid := settled) cfg .done (show fits (fresh primary.db) from by unfold fits; decide)
      (.scanned (ids := []) (job := .flush) table rfl (.idle _ _))

theorem law (driver : PublicDriver.Law) (drafts : DraftPages.Law) : Law := by
  have writer : PublicDriver.Run file opened vacant [.client .start] active service
      RangeLog.blank RangeLog.blank := .snoc .nil newWriter (.quiet trivial)
  obtain ⟨sweep, system, pending⟩ := system
  refine ⟨file, pool, bits, active, service, input sweep, disk, writer, ?_⟩
  intro c
  obtain ⟨stack, op⟩ := DurableCalls.available
    ⟨sweep.source.memory, batch.queues.direct⟩ .off false [] c.path
  have call := work sweep stack c
  have result := DurableLive.derive (a := ⟨input sweep, stack⟩) driver drafts
    (ready driver) tracked close system pending call op
  refine ⟨stack, outcome c, output c, ⟨close, system, pending, [], c.path, call, op⟩, result,
    ?_, ?_, writer.snoc result.step (.quiet trivial), ?_⟩
  · cases c <;> rfl
  · cases c <;> rfl
  · cases c <;> exact ⟨⟨old, [owner]⟩, rfl, .head _, rfl⟩

end MVCC.DurableExample
