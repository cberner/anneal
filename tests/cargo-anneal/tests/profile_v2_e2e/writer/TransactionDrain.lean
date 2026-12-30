-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionPaths

namespace TransactionDurable
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.Reclaim MVCC.LiveDriver
open TransactionInsert (file results)
open TransactionCreate (number closed)
open TransactionFill

-- Use the same edited bytes, allocation tracker and closed roots
-- with the durable memory call. Neither queue has a retirement.
def sweep (cut : HorizonFrames.Stack) : SweepRecords.Stack :=
  ⟨⟨[], [], []⟩, [], [], cut, none⟩

noncomputable def input (cut : HorizonFrames.Stack) (calls : DurableCalls.Stack) :
    DurableLive.Input :=
  ⟨⟨draft, closed, some selectedRoot, work, alloc, recorded, index, raw, shut, sweep cut⟩,
    calls⟩

theorem full : ∃ cut, FlushPages.Batch file flushed finished shut selectedRoot
    .immediate index raw shut (sweep cut) := by
  obtain ⟨cut, bound⟩ := (HorizonFrames.law flushed.window
    (SweepRecords.phase flushed .immediate)).1
  have read : QueueIndex.Loaded flushed .immediate ⟨[], [], []⟩ [] [] := by
    apply SnapshotSchedule.noRows
    intro p a h
    change none = some a at h
    cases h
  have scan : SweepRecords.Bound flushed .immediate shut none batch (sweep cut) :=
    ⟨read, bound, trivial, ⟨[], []⟩, ⟨[], []⟩, ⟨[], [], shut.pending⟩, rfl, rfl, rfl⟩
  have source : QueueJournal.Source flushed.now (batch.plan flushed (.normal .immediate))
      batch.finalWork.disk ⟨[], []⟩ [] :=
    ⟨rfl, (fun _ => rfl), (fun _ h => by cases h), (fun _ h => by cases h),
      fun _ => ⟨(fun h => by cases h), fun h => False.elim ((Nat.lt_irrefl 0) h.1)⟩⟩
  exact ⟨cut, loaded, rfl, scan,
    .start [] ⟨rfl, .nil, fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩⟩,
    ⟨rfl, fun _ h => False.elim (vacant h)⟩,
    .durable ⟨false, [], ⟨[], []⟩, []⟩ [] rfl source rfl rfl⟩

noncomputable def primary := Driver.primary flushed finished batch
def handed := DirectDrain.hand shut 1 (.normal .immediate) recorded

-- Materializing these two private grants creates allocation records
-- without any entry in the post-commit data table.
theorem empty : QueueIndex.Published primary [] [] := by
  refine ⟨rfl, rfl, fun p => ?_⟩
  have clean : primary.disk.journal p =
      if recorded.contains p then some ((batch.plan flushed (.normal .immediate)).fresh p)
      else none := by
    change (if recorded.contains p then _ else _) = _
    cases recorded.contains p <;> rfl
  rw [QueueIndex.retired, clean]
  cases recorded.contains p
  · rfl
  · simp only [ite_true, Option.bind_some, Plan.fresh]
    cases (batch.plan flushed (.normal .immediate)).owner p <;> rfl

end TransactionDurable
