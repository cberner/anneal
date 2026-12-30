-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableRowsClient
import QueueStoreProof
import QueueIndexProof

namespace MVCC.DurableRows
open Reclaim Isolation Isolation.Driver QueueIndex

theorem paged {ps cs} (ok : chunks ps = some cs) :
    cs.flatten.Perm ps := by
  have perm := (QueueStore.written ok).1
  have empty (n : Nat) : (List.replicate n ([] : List Nat)).flatten = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.nil_append, ih]
  rw [empty, List.append_nil] at perm
  exact perm

theorem contents (id n : Nat) (cs : QueueStore.Chunks) :
    (labels id n cs).flatMap Row.pages = cs.flatten := by
  induction cs generalizing n with
  | nil => rfl
  | cons ps cs ih => rw [labels, List.flatMap_cons, ih, List.flatten_cons]

theorem split {id ps vs rs} (ok : store ((id, ps) :: vs) = some rs) :
    ∃ cs tail, chunks ps = some cs ∧ store vs = some tail ∧
      rs = labels id 0 cs ++ tail := by
  rw [store] at ok
  cases a : chunks ps with
  | none => rw [a] at ok; cases ok
  | some cs =>
    cases b : store vs with
    | none => rw [a, b] at ok; cases ok
    | some tail =>
      rw [a, b] at ok
      exact ⟨cs, tail, rfl, rfl, (Option.some.inj ok).symm⟩

theorem permuted (vs : Vectors) (rs : List Row) (ok : store vs = some rs) :
    (rs.flatMap Row.pages).Perm ((vectors vs).flatMap Row.pages) := by
  induction vs generalizing rs with
  | nil => cases Option.some.inj ok; exact .nil
  | cons e vs ih =>
    obtain ⟨id, ps⟩ := e
    obtain ⟨cs, tail, drain, rest, eq⟩ := split ok
    rw [eq, List.flatMap_append, contents]
    exact (paged drain).append (ih tail rest)

def clearPart (k : Key) : Key := ⟨k.id, 0⟩

theorem key {id n p k cs} (hit : k ∈ locations (labels id n cs) p) :
    k.id = id ∧ p ∈ cs.flatten := by
  obtain ⟨r, row, eq, mem⟩ := (appears _ _ _).mpr hit
  constructor
  · rw [← eq]
    clear eq hit
    induction cs generalizing n with
    | nil => cases row
    | cons ps cs ih =>
      rw [labels, List.mem_cons] at row
      cases row with
      | inl e => rw [e]
      | inr h => exact ih h
  · rw [← contents id n]
    exact List.mem_flatMap.mpr ⟨r, row, mem⟩

theorem single {id ps p cs} (drain : chunks ps = some cs)
    (small : (locations (labels id 0 cs) p).length ≤ 1) :
    locations [⟨⟨id, 0⟩, ps⟩] p =
      (locations (labels id 0 cs) p).map clearPart := by
  have page := (paged drain).mem_iff (a := p)
  cases h : locations (labels id 0 cs) p with
  | nil =>
    have missing : ps.contains p = false := by
      apply Bool.eq_false_iff.mpr
      intro got
      have mem := page.mpr (List.contains_iff_mem.mp got)
      rw [← contents id 0] at mem
      obtain ⟨r, row, hit⟩ := List.mem_flatMap.mp mem
      have occurs := (appears (labels id 0 cs) p r.key).mp ⟨r, row, rfl, hit⟩
      rw [h] at occurs
      cases occurs
    simp only [locations, List.filter_cons, missing, Bool.false_eq_true, ite_false]
    rfl
  | cons k ks =>
    have member : k ∈ locations (labels id 0 cs) p := by rw [h]; exact .head _
    obtain ⟨name, hit⟩ := key member
    have occurs := List.contains_iff_mem.mpr (page.mp hit)
    rw [h, List.length_cons] at small
    have empty := List.eq_nil_of_length_eq_zero
      (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ small))
    rw [empty]
    simp only [locations, List.filter_cons, occurs, ite_true]
    change [Key.mk id 0] = [Key.mk k.id 0]
    rw [name]

theorem joined (a b : List Row) (p : Nat) :
    locations (a ++ b) p = locations a p ++ locations b p := by
  rw [locations, List.filter_append, List.map_append]
  rfl

theorem transfer {vs rs p} (ok : store vs = some rs)
    (small : (locations rs p).length ≤ 1) :
    locations (vectors vs) p = (locations rs p).map clearPart := by
  induction vs generalizing rs with
  | nil => cases Option.some.inj ok; rfl
  | cons e vs ih =>
    obtain ⟨id, ps⟩ := e
    obtain ⟨cs, tail, drain, rest, eq⟩ := split ok
    rw [eq, joined, List.length_append] at small
    change locations ([⟨⟨id, 0⟩, ps⟩] ++ vectors vs) p = _
    rw [eq, joined, joined, List.map_append, single drain
      (Nat.le_trans (Nat.le_add_right _ _) small), ih rest
      (Nat.le_trans (Nat.le_add_left _ _) small)]

def newer (d : Nat) (k : Key) := decide (d < k.id)

theorem filter (d : Nat) (rs : List Row) (p : Nat) :
    locations (recent d rs) p = (locations rs p).filter (newer d) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold locations recent at *
    cases h : r.pages.contains p <;> cases b : decide (d < r.key.id) <;>
      simp only [List.filter_cons, List.map_cons, newer, h, b, Bool.false_eq_true,
        ite_true, ite_false, ih]

variable {M : Type}

theorem reconcile (x : World M) (p : Nat) :
    ((expected x .immediate .data p).toList.filter (newer x.window.durable)).map clearPart =
      (expected x .deferred .data p).toList := by
  unfold expected
  cases retired x.disk .data p with
  | none => rfl
  | some k =>
    simp only [Option.bind_some]
    split
    · rfl
    · by_cases past : x.window.durable < k.id
      · simp only [past, ite_true, Option.toList_some, List.filter_cons, newer,
          decide_true, List.filter_nil, List.map_cons, List.map_nil, clearPart]
      · simp only [past, ite_false, Option.toList_some, List.filter_cons, newer,
          decide_false, Bool.false_eq_true, List.filter_nil, List.map_nil, Option.toList_none]

theorem law : Law := by
  refine ⟨permuted, ?_⟩
  intro M x a data system loaded bound
  refine ⟨bound.1, fun p => ?_⟩
  have index := (filter x.window.durable data p).trans
    (congrArg (List.filter (newer x.window.durable)) (loaded.user.2 p))
  have small : (locations (recent x.window.durable data) p).length ≤ 1 := by
    rw [index]
    apply Nat.le_trans (List.length_filter_le _ _)
    cases expected x .immediate .data p with
    | none => exact Nat.zero_le _
    | some => exact Nat.le_refl 1
  rw [transfer bound.2 small, index, reconcile]

end MVCC.DurableRows
