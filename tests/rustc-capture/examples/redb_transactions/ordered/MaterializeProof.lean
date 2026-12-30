-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MaterializeClient
import DurableRowsProof
import PaginationProof

namespace MVCC.Materialize
open Reclaim Isolation Isolation.Driver QueueIndex
open GuardOps (State)

variable {x : State} {vs : Vectors} {rs : List Row}

theorem absent {p} (miss : p ∉ rs.flatMap Row.pages) :
    locations rs p = [] := by
  cases h : locations rs p with
  | nil => rfl
  | cons k rest =>
    have hit := (appears rs p k).mpr (by rw [h]; exact .head _)
    obtain ⟨r, mem, _, page⟩ := hit
    exact False.elim (miss (List.mem_flatMap.mpr ⟨r, mem, page⟩))

theorem small (p : Nat) (once : (rs.flatMap Row.pages).Nodup) :
    (locations rs p).length ≤ 1 := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    rw [List.flatMap_cons] at once
    obtain ⟨_, tail, apart⟩ := List.nodup_append.mp once
    rw [locations, List.filter_cons]
    split
    · rename_i hit
      have miss : p ∉ rs.flatMap Row.pages := fun h =>
        apart p (List.contains_iff_mem.mp hit) p h rfl
      rw [List.map_cons]
      change (r.key :: locations rs p).length ≤ 1
      rw [absent miss]
      exact Nat.le_refl 1
    · exact ih tail

def adjust (d i : Nat) (k : Key) :=
  if d < k.id then Key.mk k.id i else k

theorem persist (x : State) (rs : List Row) (p : Nat) :
    expected (numbered x rs) .immediate .data p =
      (expected x .immediate .data p).map
        (adjust x.window.durable (PhysicalDriver.part rs p)) := by
  let i := PhysicalDriver.part rs p
  unfold expected retired numbered
  rw [World.pagination]
  cases x.disk.journal p with
  | none => rfl
  | some a =>
    cases a with
    | mk f born key post =>
      cases f with
      | system => rfl
      | data =>
        cases key with
        | none => rfl
        | some k =>
          let actual := x.pageKey i .data k
          change (if x.source.id < actual.id then none else some actual) =
            (if x.source.id < k.id then none else some k).map _
          rw [show actual.id = k.id from x.pageKey_id _ _ _]
          split
          · rfl
          · rename_i valid
            have prior := Nat.le_of_not_lt valid
            unfold actual
            simp only [World.pageKey, prior, and_true, Option.map_some]
            rfl

theorem system (x : State) (rs : List Row) (p : Nat) :
    expected (numbered x rs) .immediate .system p = expected x .immediate .system p := by
  unfold expected retired numbered
  rw [World.pagination]
  cases x.disk.journal p with
  | none => rfl
  | some a =>
    cases a with
    | mk f born key post => cases f <;> cases key <;> rfl

open DurableRows (newer clearPart)

-- A physical page occurs in at most one data row. A recent key
-- determines its id from the map, and its part from the row itself.
theorem classified (d : Nat) (keys : List Key) (k : Option Key)
    (once : keys.length ≤ 1)
    (prior : keys.filter (old d) = k.toList.filter (old d))
    (latest : (keys.filter (newer d)).map clearPart =
      (k.toList.filter (newer d)).map clearPart) :
    keys = (k.map (adjust d ((keys.head?.map Key.part).getD 0))).toList := by
  cases keys with
  | nil =>
    cases k with
    | none => rfl
    | some t =>
      by_cases early : t.id ≤ d
      · simp only [old, early, decide_true, Option.toList_some, List.filter_cons,
          ite_true, List.filter_nil] at prior
        cases prior
      · have late := Nat.lt_of_not_ge early
        simp only [newer, late, decide_true, Option.toList_some, List.filter_cons,
          ite_true, List.filter_nil, List.map_cons, List.map_nil] at latest
        cases latest
  | cons t rest =>
    have empty := List.eq_nil_of_length_eq_zero
      (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ once))
    subst rest
    by_cases early : t.id ≤ d
    · rw [List.filter_cons, show old d t = true from decide_eq_true early,
        ite_eq_left rfl, List.filter_nil] at prior
      cases k with
      | none => cases prior
      | some u =>
        have mem : t ∈ (some u).toList.filter (old d) := by rw [← prior]; exact .head _
        cases List.mem_singleton.mp (List.mem_filter.mp mem).1
        rw [Option.map_some, adjust, ite_eq_right (Nat.not_lt_of_ge early)]
        rfl
    · have late := Nat.lt_of_not_ge early
      rw [List.filter_cons, show newer d t = true from decide_eq_true late,
        ite_eq_left rfl, List.filter_nil, List.map_cons, List.map_nil] at latest
      cases k with
      | none => cases latest
      | some u =>
        have mem : clearPart t ∈ ((some u).toList.filter (newer d)).map clearPart := by
          rw [← latest]; exact .head _
        obtain ⟨v, existsKey, same⟩ := List.mem_map.mp mem
        have eq : v = u := List.mem_singleton.mp (List.mem_filter.mp existsKey).1
        subst v
        have id := congrArg Key.id same
        change u.id = t.id at id
        rw [Option.map_some, adjust, id, ite_eq_left late]
        rfl

theorem matched (h : Input x vs rs) :
    Matches (numbered x rs) .immediate .data rs := by
  refine ⟨h.valid, fun p => ?_⟩
  have size := small p (ordered _ _ _ h.valid).1.unique
  have later := DurableRows.filter x.window.durable rs p
  have bound : (locations (DurableRows.recent x.window.durable rs) p).length ≤ 1 := by
    rw [later]
    exact Nat.le_trans (List.length_filter_le _ _) size
  have current := (DurableRows.transfer h.write bound).symm.trans (h.detached.2 p)
  rw [later, ← DurableRows.reconcile] at current
  rw [persist]
  exact classified _ _ _ size (h.prior p) current

theorem retained (x : State) (rs : List Row) (p : Nat) :
    expected (numbered x rs) .deferred .data p = expected x .deferred .data p := by
  have injective (a b : Option Key) (eq : a.toList = b.toList) : a = b := by
    cases a <;> cases b <;> simp only [Option.toList_some, Option.toList_none,
      List.cons.injEq, and_true] at eq <;> cases eq <;> rfl
  apply injective
  rw [← DurableRows.reconcile, ← DurableRows.reconcile, persist]
  change (((expected x .immediate .data p).map
    (adjust x.window.durable (PhysicalDriver.part rs p))).toList.filter
      (newer x.window.durable)).map clearPart = _
  cases expected x .immediate .data p with
  | none => rfl
  | some k =>
    rw [Option.map_some, adjust]
    split
    · rename_i hit
      simp only [Option.toList_some, List.filter_cons, newer, hit, decide_true,
        ite_true, List.filter_nil, List.map_cons, List.map_nil, clearPart]
    · rfl

theorem law : Law := by
  intro x vs rs h
  refine ⟨matched h, ⟨h.detached.1, ?_⟩, ?_, ?_⟩
  · intro p
    rw [retained]
    exact h.detached.2 p
  · intro a sys eq user admin indexed
    refine ⟨⟨user, admin, matched h, indexed.1, ?_⟩, ?_⟩
    · intro p
      rw [system]
      exact indexed.2 p
    · unfold DurableRows.Bound
      rw [eq]
      exact ⟨h.detached.1, h.write⟩
  · intro f s w active
    exact ⟨trivial, .paginate rs active h.detached h.write h.valid⟩

end MVCC.Materialize
