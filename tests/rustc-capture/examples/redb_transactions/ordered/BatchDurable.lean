-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchDeferred
import MaterializeProof
import DurableExampleProof

namespace MVCC.Materialize.Batch
open Reclaim Isolation PublicMap

def next := Writers.start published.db
def finalDraft := Writers.finishData next none []
def prepared := issued.flushed next none issued.work
def sealedState := NativePrepare.shut pending.alloc pending
def finalBatch := { Schedule.flush issued.work (fun _ => false) with
  present := QueueIndex.present [] }
def closed := Driver.primary prepared finalDraft (index.label finalBatch)
def cleared := DirectDrain.hand sealedState 2 (.normal .immediate) []

def input (sweep : SweepRecords.Stack) : FlushCalls.Input :=
  ⟨next, none, none, issued.work, pending.alloc, [], index, finalBatch, sealedState, sweep⟩

theorem during : QueueIndex.Loaded prepared .immediate source rs [] := by
  have h := (checked Materialize.law).1
  exact ⟨h.first, h.second, ⟨h.user.1, h.user.2⟩, h.admin.1, h.admin.2⟩

theorem durableRows :
    ∃ sweep, (input sweep).SystemBatch schema issued pending .immediate ∧
      DurableRows.Bound prepared sweep.source sweep.data ∧ sweep.source = source ∧
      sweep.data = rs := by
  have empty : QueueJournal.Source prepared.now
      ((index.label finalBatch).plan prepared (.normal .immediate)) prepared.disk
      ⟨[], []⟩ [] :=
    ⟨rfl, (fun _ => rfl), (fun _ h => by cases h), (fun _ h => by cases h),
      fun _ => ⟨(fun h => by cases h), fun h => False.elim (Nat.lt_irrefl _ h.1)⟩⟩
  obtain ⟨cutoff, limit⟩ :=
    (HorizonFrames.law prepared.window (SweepRecords.phase prepared .immediate)).1
  let sweep : SweepRecords.Stack := ⟨source, rs, [], cutoff, none⟩
  have swept : SweepRecords.Bound prepared .immediate sealedState none
      (index.label finalBatch) sweep :=
    ⟨during, limit, trivial, ⟨[], []⟩, ⟨[], []⟩, ⟨[], [], sealedState.pending⟩, rfl, rfl, rfl⟩
  have h := (checked Materialize.law).2
  refine ⟨sweep, ?_, ⟨h.1, h.2⟩, rfl, rfl⟩
  exact ⟨directory _ _ rfl, rfl, swept,
    .start [] ⟨rfl, .nil, fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩⟩,
    ⟨rfl, fun _ hit => False.elim (Isolation.vacant hit)⟩,
    .durable NativePrepare.Client.request [] rfl empty rfl rfl⟩

-- These pages are older than the writer and untouched by the new
-- commit. They must retain their physical keys in the epilogue.
theorem finalKey (p : Nat) :
    QueueIndex.retired closed.disk .data p = QueueIndex.expected issued .immediate .data p := by
  let plan := (index.label finalBatch).plan prepared (.normal .immediate)
  have saved : closed.disk.journal p = (issued.disk.journal p).map (plan.update p) := rfl
  have old : issued.disk.journal p =
      (writer.disk.journal p).map (writer.numbered (PhysicalDriver.part rs p)) := rfl
  rw [QueueIndex.expected, QueueIndex.retired, QueueIndex.retired, saved, old, released]
  split <;> rfl

theorem table : QueueIndex.Published closed file rs := by
  refine ⟨loaded, sorted, fun p => ?_⟩
  rw [finalKey]
  exact during.user.2 p

def outcome := DurableExample.Case.done.path

theorem durable : ∃ a, LiveDriver.Invoke schema issued pending closed cleared
    (.durable a [] outcome) ∧ a.flush.sweep.source = source ∧ a.flush.sweep.data = rs := by
  obtain ⟨sweep, full, write, eq, data⟩ := durableRows
  obtain ⟨stack, op⟩ := DurableCalls.available
    ⟨sweep.source.memory, finalBatch.queues.direct⟩ .off false [] outcome
  have close : WriteDirectory.Call schema issued next pending none none
      issued.work pending.alloc [] :=
    .close (r := none) (i := issued.work) (set := []) 0 rfl
      (fun h => by cases h) (.skip (.inl rfl)) .nil rfl (.refl _)
  refine ⟨⟨input sweep, stack⟩, ⟨close, full, write, ?_, op⟩, eq, data⟩
  exact .write (mid := cleared) DurableExample.cfg .done
    (show fits (fresh closed.db) from by unfold fits; decide)
    (.scanned (ids := []) (job := .flush) table rfl (.idle _ _))

end MVCC.Materialize.Batch
