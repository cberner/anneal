-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanVerified
public import Anneal.Redb.Mutation

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.Redb Anneal.Redb.Retained Anneal.Redb.Mutation

/-!
For delete_leaf_at_position the Rust caller supplies one index. Recover
the actual surviving sequence from that index. The planner's Rebuild
answer permits an in-place update only when both the caller and the
allocator agree. In that case the guard can keep the leaf live until
drop. The final store obligation is a single local page write, without
a premise on the resulting contents or shape of the tree.
-/

private theorem nothing_erased {i xs kept cut} (e : Erases i xs [] kept cut) :
    kept = xs := by
  induction xs generalizing i kept cut with
  | nil => cases e; rfl
  | cons x xs ih =>
    cases e with
    | keep _ rest => exact congrArg (List.cons x) (ih rest)

theorem single_index {i : Nat} {left right kept : List Entry} {e : Entry} {cut}
    (edit : Erases i (left ++ e :: right) [i + left.length] kept cut) :
    kept = left ++ right := by
  induction left generalizing i kept cut with
  | nil =>
    cases edit with
    | keep _ rest =>
      have late := (rest.bounds i (.head _)).1
      exact False.elim (Nat.not_succ_le_self i late)
    | erase _ rest => exact nothing_erased rest
  | cons x left ih =>
    rw [List.length_cons, Nat.add_succ, ← Nat.succ_add] at edit
    generalize hi : i + 1 + left.length = k at edit
    have later : i < k := by rw [← hi]; exact Nat.le_add_right _ _
    cases edit with
    | keep _ rest =>
      rw [← hi] at rest
      exact congrArg (List.cons x) (ih rest)
    | erase => exact False.elim (Nat.lt_irrefl _ later)

theorem rebuild_iff (fmt : Layout) (kept : List Entry) :
    decision fmt kept = 2 ↔ deletePlan fmt true true kept = .removeOnDrop := by
  unfold decision deletePlan
  cases Nat.decEq kept.length 0 with
  | isTrue empty =>
    rw [ite_eq_left empty,ite_eq_left empty]
    exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | isFalse nonempty =>
    rw [ite_eq_right nonempty,ite_eq_right nonempty]
    cases Nat.lt_or_ge (leafBytes fmt kept.length (payloadBytes kept)) (Nat.div fmt.pageSize 3) with
    | inl small =>
      rw [ite_eq_left small,ite_eq_left small]
      exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
    | inr large =>
      have keep := Nat.not_lt_of_ge large
      rw [ite_eq_right keep,ite_eq_right keep]
      exact ⟨fun _ => rfl,fun _ => rfl⟩

namespace Site

variable {cm : CallerMemory} {fmt : Layout} {ptr p : PtrVal} {len : UInt64}
    {raw : Bytes} {left right : List Entry} {e : Entry}

theorem plan_at_index (a : Site)
    (valid : ValidEntryArgsTb a.method (a.request cm))
    (st : Store a cm ptr)
    (pg : Pages a cm fmt raw (left ++ e :: right) [left.length] p len)
    (key : fmt.keyWidth = a.width) (val : fmt.valueWidth = a.width)
    (hp : fmt.pageSize < Retained.limit) (fits : LeafFits fmt raw (left ++ e :: right))
    (small : raw.length < Retained.limit) :
    let assumptions := contracts fmt.pageSize
    let q := a.request cm
    WellFormedWithQueriesTb assumptions a.prog q ∧
      ¬ DivergesWithQueriesTb assumptions a.prog q ∧
      ∀ out, ReachesQueryResultTb assumptions a.prog q (.done out) ↔
        out = terminal fmt (left ++ right) cm := by
  have inside : left.length < (left ++ e :: right).length := by
    rw [List.length_append,List.length_cons,Nat.add_succ]
    exact Nat.succ_le_succ (Nat.le_add_right _ _)
  let ⟨wf,term,kept,cut,edit,run⟩ := a.plan_leaf_delete_exact valid st pg key val hp fits small
    ⟨Nat.zero_le _,inside,True.intro⟩
  have target := single_index (i := 0) (left := left) (e := e) (right := right)
    (kept := kept) (cut := cut) (by rw [Nat.zero_add]; exact edit)
  rw [target] at run
  exact ⟨wf,term,run⟩

/-- Connect the original planner to the dirty, in-place branch of
delete_leaf_at_position. The premise that the leaf stays reachable
and has its old image refers to the tree *before* the deferred write.
The header loses one immediately. Only the indexed entry is gone once
the write completes, at arbitrary depth. -/
theorem dirty_leaf (a : Site)
    (valid : ValidEntryArgsTb a.method (a.request cm))
    (st : Store a cm ptr)
    (pg : Pages a cm fmt raw (left ++ e :: right) [left.length] p len)
    (key : fmt.keyWidth = a.width) (val : fmt.valueWidth = a.width)
    (hp : fmt.pageSize < Retained.limit) (fits : LeafFits fmt raw (left ++ e :: right))
    (small : raw.length < Retained.limit)
    {ord s oldRoot n xs t root h pages page}
    (before : Counted fmt ord s oldRoot n xs)
    (row : Row fmt (decodePage fmt) ord t h [root] [] pages xs)
    (unique : UniquePages pages) (member : page ∈ pages) (live : t page = some raw) :
    let q := a.request cm
    let assumptions := contracts fmt.pageSize
    let rebuild := TerminalOut.returned ⟨result (left ++ right).length 2,cm⟩
    let ready := ReachesQueryResultTb assumptions a.prog q (.done rebuild)
    WellFormedWithQueriesTb assumptions a.prog q ∧
      ¬ DivergesWithQueriesTb assumptions a.prog q ∧
      (ready ↔ deletePlan fmt true true (left ++ right) = .removeOnDrop) ∧
      (ready → 0 < n ∧ nextLength n (some e) none = some (n - 1) ∧
        PendingRemoval fmt ord t root (n - 1) xs page e left right ∧
        ∀ u dst, Written t u page dst → decodePage fmt dst = some (.leaf (left ++ right)) →
          ∃ ys, Removed e xs ys ∧ Counted fmt ord u (some root) (n - 1) ys) := by
  let ⟨wf,term,run⟩ := a.plan_at_index valid st pg key val hp fits small
  let rebuild := TerminalOut.returned ⟨result (left ++ right).length 2,cm⟩
  have exactPlan : ReachesQueryResultTb (contracts fmt.pageSize) a.prog
      (a.request cm) (.done rebuild) ↔
        deletePlan fmt true true (left ++ right) = .removeOnDrop := by
    rw [run,← rebuild_iff]
    unfold rebuild terminal
    constructor
    · intro eq
      generalize decision fmt (left ++ right) = d at eq ⊢
      cases eq
      rfl
    · intro eq
      rw [eq]
  refine ⟨wf,term,exactPlan,?_⟩
  intro ready
  let ⟨positive,smaller,pending⟩ := defer_removal before row unique member live pg.decoded
    (exactPlan.mp ready)
  exact ⟨positive,smaller,pending,fun _ _ write read => pending.complete write read⟩

end Site
end Removals.Plan
