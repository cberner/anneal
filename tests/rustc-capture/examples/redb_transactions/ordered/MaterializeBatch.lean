-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MaterializeClient
import QueueIndexProof
import Schedule
import Init.Data.List.Nat.Range

namespace MVCC.Materialize.Batch
open Reclaim Isolation Isolation.Driver QueueIndex
open GuardOps (State)

-- A reader of version zero survives the writer retiring these
-- 401 pages. Keep its registration into the next durable sweep.
def pages := 400 :: List.range 400
def vs : Vectors := [(1, pages)]
def rs : List Row := [⟨⟨1, 0⟩, List.range 400⟩, ⟨⟨1, 1⟩, [400]⟩]

def disk : Disk :=
  ⟨⟨fun p => if pages.contains p then some (List.replicate 4096 0) else none, []⟩,
   fun p => if pages.contains p then some ⟨.data, 0, none, false⟩ else none⟩

def origin : State := { World.empty [] [] with work := Work.start disk 0 }
def start := origin.acquire.start
def firstWriter := Writers.start origin.acquire.db
def closing := start.flushed firstWriter none start.work
def draft := Writers.finishData firstWriter none []
def batch := { Schedule.flush start.work pages.contains with
    stored := ⟨true, false⟩, present := QueueIndex.present [] }
def published := install closing draft (.normal .deferred) batch false
def writer := published.start

theorem uniqueOf (xs : List Nat) (once : xs.Nodup) :
    QueueIndex.unique xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at once
    have miss := Bool.eq_false_iff.mpr (fun h => once.1 (List.contains_iff_mem.mp h))
    rw [QueueIndex.unique, miss, ih once.2]
    rfl

-- Prove this by appending the next number. The library proof via
-- pairwise_lt_range' introduces a choice of a predecessor.
theorem once {n : Nat} : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, .cons (fun _ h => by cases h) .nil, ?_⟩
    intro i mem j tail
    cases List.eq_of_mem_singleton tail
    exact Nat.ne_of_lt (List.mem_range.mp mem)

theorem sorted : check writer.now .data rs = true := by
  have full : (List.range 400).isEmpty = false := by
    apply List.isEmpty_eq_false_iff_exists_mem.mpr
    exact ⟨0, List.mem_range.mpr (by decide)⟩
  rw [check, Bool.and_eq_true]
  constructor
  · rw [rs, valid]
    simp only [full]
    rfl
  · apply uniqueOf
    rw [rs, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    dsimp only
    have result := once (n := 401)
    rw [List.range_succ (n := 400)] at result
    exact result

theorem released (p : Nat) :
    writer.disk.journal p =
      if pages.contains p then some ⟨.data, 0, some ⟨1, 0⟩, false⟩ else none := by
  let plan := batch.plan start (.normal .deferred)
  change ((if pages.contains p then some ⟨.data, 0, none, false⟩ else none).map
    (plan.update p)) = _
  split
  · rename_i hit
    rw [Option.map_some, Plan.update, show plan.released p = true from hit]
    rfl
  · rfl

theorem oldJournal (p : Nat) :
    expected writer .immediate .data p =
      if pages.contains p then some ⟨1, 0⟩ else none := by
  rw [expected, retired, released]
  split <;> rfl

theorem detached : Matches writer .deferred .data (DurableRows.vectors vs) := by
  constructor
  · rw [check, Bool.and_eq_true]
    refine ⟨rfl, uniqueOf _ ?_⟩
    change (pages ++ []).Nodup
    rw [List.append_nil, pages, List.nodup_cons]
    exact ⟨fun h => Nat.lt_irrefl _ (List.mem_range.mp h), once⟩
  · intro p
    rw [expected, retired, released]
    change locations [⟨⟨1, 0⟩, pages⟩] p = _
    rw [locations, List.filter_cons]
    change List.map Row.key (if pages.contains p then _ else _) = _
    cases pages.contains p <;> rfl

theorem ready : Input writer vs rs := by
  refine ⟨?_, detached, ?_, sorted⟩
  · intro p
    rw [oldJournal, rs, locations, List.filter_cons, List.filter_cons]
    cases pages.contains p <;> cases (List.range 400).contains p <;>
      cases [400].contains p <;> rfl
  · change DurableRows.store [(1, 400 :: List.range 400)] = some rs
    rw [DurableRows.store, DurableRows.chunks, List.length_cons, List.length_range]
    change (QueueStore.write 400 (400 :: List.range 400) [[], []]).bind _ = _
    rw [QueueStore.write]
    simp only [List.append_nil, List.length_cons, List.length_range]
    rfl

theorem lastPart : locations rs 400 = [⟨1, 1⟩] := by
  have absent : (List.range 400).contains 400 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact Nat.lt_irrefl _ (List.mem_range.mp (List.contains_iff_mem.mp h))
  rw [locations, rs, List.filter_cons]
  simp only [absent, Bool.false_eq_true, ite_false]
  rfl

theorem boundary (law : Law) :
    expected writer .immediate .data 400 = some ⟨1, 0⟩ ∧
    expected (numbered writer rs) .immediate .data 400 = some ⟨1, 1⟩ ∧
    ¬Matches writer .immediate .data rs ∧
    Matches (numbered writer rs) .immediate .data rs := by
  have next := (law writer vs rs ready).1
  have old := oldJournal 400
  have prior : expected writer .immediate .data 400 = some ⟨1, 0⟩ := old
  refine ⟨prior, ?_, ?_, next⟩
  · exact (atKey _ _).mp (by rw [← next.2 400, lastPart]; exact .head _)
  · intro stale
    have found := stale.2 400
    rw [lastPart, prior] at found
    cases found

-- An intervening sweep can remove the last page. Only one row
-- remains, so the first page no longer needs the extra part.
theorem filtered (xs : List Nat) (len : xs.length = 399) :
    DurableRows.store [(1, 400 :: xs)] = some [⟨⟨1, 0⟩, 400 :: xs⟩] := by
  rw [DurableRows.store, DurableRows.chunks, List.length_cons, len]
  change (QueueStore.write 400 (400 :: xs) [[]]).bind _ = _
  rw [QueueStore.write]
  simp only [List.append_nil, List.length_cons, len]
  rfl

end MVCC.Materialize.Batch
