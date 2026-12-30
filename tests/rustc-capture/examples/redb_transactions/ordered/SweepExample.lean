-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepImageProof
import NativePrepareClient

namespace MVCC.SweepImage.Example
open Reclaim Isolation Schedule Schedule.Post

-- Transactions 1 and 2 are both pending. The root created by the
-- first was retired in the second. Writer 3 may claim it directly.
-- A durable pre-publication sweep still sees the ancestor at 0.
def source : Tables := ⟨⟨[], [(2, [0])], []⟩, rows, []⟩

def index : Unpersisted.State :=
  ⟨Unpersisted.recent barrier.window.durable barrier.disk.journal,
   (fun | 0 => some 1 | 1 => some 2 | _ => none),
   (fun | 1 => [0] | 2 => [1] | _ => []),
   Unpersisted.postPage barrier.window.durable barrier.disk.journal⟩

def ready := { NativePrepare.Client.ready with pending := index }

theorem checked : Unpersisted.Matches barrier.window.durable barrier.disk index := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro id p
    match id, p with
    | 0, 0 | 0, 1 | 0, _+2 | 1, 0 | 1, 1 | 1, _+2 | 2, 0 | 2, 1 | 2, _+2
    | _+3, 0 | _+3, 1 | _+3, _+2 => simp [index]
  · intro id
    match id with
    | 0 | 1 | 2 | _+3 => simp [index]
  · intro p id h
    match p with
    | 0 =>
      cases h
      exact ⟨rfl, firstRow, rfl, rfl, rfl⟩
    | 1 =>
      cases h
      exact ⟨rfl, ⟨.data, 2, none, false⟩, rfl, rfl, rfl⟩
    | _+2 => cases h

theorem loaded : source.Loaded barrier .deferred := by
  refine ⟨rfl, rfl, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro p
    cases Nat.decEq p 0 with
    | isTrue eq => subst p; rfl
    | isFalse ne =>
      have absent : QueueIndex.expected barrier .deferred .data p = none := by
        cases e : QueueIndex.expected barrier .deferred .data p with
        | none => rfl
        | some k =>
          let ⟨_, _, entry, _, stamp, _⟩ := (QueueIndex.membership _ _ _ _ _).mp e
          exact False.elim (ne (retirement entry stamp).1)
      rw [absent]
      simp [source, QueueIndex.locations, Post.rows, ne]
  · intro p
    cases e : QueueIndex.expected barrier .deferred .system p with
    | none => rfl
    | some k =>
      let ⟨a, _, entry, family, stamp, _⟩ := (QueueIndex.membership _ _ _ _ _).mp e
      have eq := (retirement entry stamp).2.1
      subst a
      cases family

def data : Driver.Loops.Batch := ⟨[[0]], [2]⟩
def empty : Driver.Loops.Batch := ⟨[], []⟩
def released : SweepPlan.Output := ⟨[0], [[]], Unpersisted.erase index 0⟩

theorem run (stop) :
    ∃ i : Sample, ∃ h p, Applied barrier .deferred ready stop source i data empty released h p := by
  have replay := law _ barrier .deferred ready stop source loaded checked
  obtain ⟨i, entry⟩ := replay.1
  obtain ⟨d, u, out, h, p, done⟩ := replay.2 _ _ _ _ i entry
  have plan : some (data, empty) = some (d, u) := done.trace.schedule
  cases plan
  have eq : some released = some out := by
    cases stop with
    | none => exact done.trace.calls
    | some n => cases n <;> exact done.trace.calls
  cases eq
  exact ⟨i, h, p, done⟩

-- Failure to open the system table does not undo a successful
-- claim. It does prevent marking id 2. The same data callback and
-- tracker lookup on the success route remove the work hint.
theorem partialScan :
    (∃ i : Sample, i.marks = [] ∧ ∃ t p, Applied barrier .deferred ready
      (some 0) source i data empty released t p) ∧
    (∃ i : Sample, WorkImage.removed i.marks = [2] ∧ ∃ t p,
      Applied barrier .deferred ready none source i data empty released t p) ∧
    index.pages 0 = true ∧ released.state.pages 0 = false ∧
    released.state.byId 1 = [] ∧ released.state.byId 2 = [1] := by
  obtain ⟨i, t, p, bad⟩ := run (some 0)
  obtain ⟨j, u, q, ok⟩ := run none
  exact ⟨⟨i, bad.marks.interrupted (by intro h; cases h), t, p, bad⟩,
    ⟨j, ok.marks.ids, u, q, ok⟩, rfl, rfl, rfl, rfl⟩

theorem swapped {i : Sample} (start : Entered barrier .deferred ready none source i) :
    ¬Entered barrier .deferred ready (some 0) source i := by
  intro bad
  have full := start.marks data empty rfl
  have short := bad.marks data empty rfl
  cases eq : i.marks <;> rw [eq] at full short
  · cases full
  · cases short

end MVCC.SweepImage.Example
