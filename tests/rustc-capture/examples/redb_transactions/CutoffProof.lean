-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CutoffClient
import LivePinsProof
import HorizonCodeProof

namespace MVCC.Cutoff
open Reclaim

theorem member (i n : Nat) (xs : List Nat) :
    i ∈ enter n xs ↔ i = n ∨ i ∈ xs := by
  induction xs with
  | nil => exact List.mem_cons
  | cons x xs ih =>
    rw [enter]
    split
    · exact List.mem_cons
    · split
      · rename_i eq
        subst x
        rw [List.mem_cons]
        exact ⟨fun h => .inr h, fun h => h.elim Or.inl id⟩
      · rw [List.mem_cons, ih, List.mem_cons, or_left_comm]

theorem inserted (n : Nat) {xs : List Nat} (order : xs.Pairwise Nat.lt) :
    (enter n xs).Pairwise Nat.lt := by
  induction xs with
  | nil => exact .cons (fun _ h => by cases h) .nil
  | cons x xs ih =>
    let ⟨first, rest⟩ := List.pairwise_cons.mp order
    rw [enter]
    split
    · rename_i lt
      refine .cons ?_ order
      intro i h
      cases List.mem_cons.mp h with
      | inl eq => subst i; exact lt
      | inr m => exact Nat.lt_trans lt (first i m)
    · rename_i ge
      split
      · exact order
      · rename_i ne
        refine .cons ?_ (ih rest)
        intro i h
        cases (member i n xs).mp h with
        | inl eq =>
          subst i
          exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt ge) (Ne.symm ne)
        | inr m => exact first i m

theorem ordered (xs : List Nat) : (keys xs).Pairwise Nat.lt ∧
    ∀ i, i ∈ keys xs ↔ i ∈ xs := by
  induction xs with
  | nil => exact ⟨.nil, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    refine ⟨inserted _ ih.1, ?_⟩
    intro i
    rw [keys, member, ih.2, List.mem_cons]

theorem choose {xs ys : List Nat} (order : xs.Pairwise Nat.lt)
    (mem : ∀ i, i ∈ xs ↔ i ∈ ys) (n : Nat) :
    xs.head?.getD n = first n ys ∧ successor n xs.head? = limit n ys := by
  cases xs with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, rfl⟩
    | cons i is => exact False.elim (List.not_mem_nil ((mem i).mpr (.head _)))
  | cons a as =>
    have atHead := (mem a).mp (.head _)
    cases ys with
    | nil => cases atHead
    | cons b bs =>
      have eq : a = least b bs := by
        refine Nat.le_antisymm ?_ (least_le b bs a atHead)
        cases List.mem_cons.mp ((mem _).mpr (least_mem b bs)) with
        | inl same => exact Nat.le_of_eq same.symm
        | inr tail => exact Nat.le_of_lt ((List.pairwise_cons.mp order).1 _ tail)
      exact ⟨eq, congrArg Nat.succ eq⟩

theorem iterate (ks xs : List Nat) :
    pending ks xs = some (xs.filter ks.contains).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pending, List.filter_cons]
    cases e : ks.contains x with
    | false => exact ih
    | true => rfl

theorem nextPending (w : Window) (tx : Nat) :
    query w (.deferred tx) = some (limit tx w.secondary) := by
  let ⟨order, mem⟩ := ordered w.pins
  have table : (rows w.durable w.pending).map Prod.fst = w.pending := by
    unfold rows
    rw [List.map_map]
    exact List.map_id _
  have sub : ∀ i, i ∈ (keys w.pins).filter w.pending.contains ↔
      i ∈ w.secondary := by
    intro i
    rw [Window.secondary, List.mem_filter, List.mem_filter, mem]
  rw [query, table, iterate, Option.map_some]
  exact congrArg some (choose (order.filter _) sub tx).2

theorem lastSave {M} (xs : List (Savepoint M)) :
    xs.reverse.head? = Saves.oldest xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.head?_append, ih, Saves.oldest]
    cases Saves.oldest xs <;> rfl

theorem saveFloor {M} (s : Saves M) : purge s = s.horizon := by
  dsimp only [purge, registered]
  rw [← List.head?_filter, List.filter_reverse, List.filter_filter]
  have same : (s.live.filter (fun p => !(s.deleted.contains p.name) && p.valid)) =
      s.survivors := by
    unfold Saves.survivors
    apply congrArg (fun f => s.live.filter f)
    funext p
    exact Bool.and_comm _ _
  rw [same, lastSave, Saves.horizon]
  cases Saves.oldest s.survivors <;> rfl

theorem law : Law := by
  refine ⟨HorizonCode.tracker, HorizonCode.work, HorizonCode.purge, ?_, ?_⟩
  · intro M db t w live
    let ⟨ord, mem⟩ := ordered w.pins
    refine ⟨ord, fun id => (mem id).trans (LivePins.support _ _ _ _ _).symm,
      fun order => ⟨?_, saveFloor _⟩⟩
    exact List.pairwise_reverse.mpr
      ((order.2.filter Savepoint.valid).imp fun h => h.1)
  · intro w
    let ⟨ord, mem⟩ := ordered w.pins
    let ⟨work, seen⟩ := ordered w.work
    refine ⟨?_, fun hi => (choose work seen hi).1, ?_⟩
    · intro phase
      rw [decoded]
      cases phase with
      | durable tx => exact congrArg some (choose ord mem tx).2
      | deferred tx => exact nextPending w tx
      | after purge => rw [query, high, (choose ord mem _).2]
    · intro id
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, seen]

end MVCC.Cutoff
