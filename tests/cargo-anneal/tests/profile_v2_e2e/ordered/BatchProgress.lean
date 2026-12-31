-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchProgressSpec
import SpliceProofs

namespace TreeFlow.SpliceRun.Progress
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir
open Splice (Arm)
open Packing (Supply)

private theorem consume {α : Type} {xs : List α} (more : List (List α))
    (live : xs ≠ []) : more.flatten.length < (xs :: more).flatten.length := by
  rw [List.flatten_cons, List.length_append]
  exact Nat.lt_add_of_pos_left (List.length_pos_iff.mpr live)

private theorem leaves (gs : Supply) (i : Nat) (plan : List (List Entry))
    (live : ∀ xs, xs ∈ plan → xs ≠ []) :
    Groups (fun k => (gs k).make) i plan (Packing.writes gs i plan) := by
  induction plan generalizing i with
  | nil => exact .done i
  | cons xs more ih =>
    exact .step (consume more (live xs (.head _)))
      (ih (i + 1) fun ys h => live ys (.tail _ h))

private theorem branches (gs : Supply) (i : Nat) (plan : List (List Arm))
    (live : ∀ xs, xs ∈ plan → 2 ≤ xs.length) :
    Groups (fun k => Level.write (gs k)) i plan (Level.writes gs i plan) := by
  induction plan generalizing i with
  | nil => exact .done i
  | cons xs more ih =>
    have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) (live xs (.head _))
    exact .step (consume more (List.length_pos_iff.mp pos))
      (ih (i + 1) fun ys h => live ys (.tail _ h))

private theorem pack (level : Level.Law) {c : Config} {xs : List Arm}
    (gs : Supply) (ok : Level.Inputs c xs) :
    Branches c xs gs := by
  obtain ⟨flat, sized, result⟩ := level.2 c xs ok
  have build := (result gs).1
  exact ⟨build, flat, branches gs 0 _ fun ys h => (sized ys h).1⟩

theorem spine (level : Level.Law) {c : Config} {fs : List Frame} {xs : List Arm}
    (stages : Stages c fs xs) : Spine fs xs := by
  induction fs generalizing xs with
  | nil => exact .done xs
  | cons a fs ih =>
    let ⟨_, _, call, _, next⟩ := stages
    refine .step (Nat.lt_succ_self _) call ?_ (ih next)
    intro rebuild
    unfold Frame.Called at call
    rw [rebuild] at call
    exact pack level a.supply call.2.1

namespace LeafPass

private theorem advances {total i : Nat} {front : List (List Entry)}
    {tail : List Entry} (live : ∀ xs, xs ∈ front → xs ≠ [])
    (size : i + front.flatten.length + tail.length = total) :
    Advances total tail i front := by
  induction front generalizing i with
  | nil => exact size
  | cons xs more ih =>
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc] at size
    have bound : i + xs.length ≤ total :=
      size ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have lt : i < i + xs.length :=
      Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (live xs (.head _)))
    exact ⟨bound, Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt bound) lt,
      ih (fun ys m => live ys (.tail _ m)) size⟩

theorem runs {b : Batch} (live : ∀ xs, xs ∈ b.plan → xs ≠ [])
    (call : Packing.Replacement b.c b.entries b.first b.sep) : Runs b := by
  obtain ⟨front, tail, es, cut, flat, plan, small, trace⟩ := call
  refine ⟨front, tail, es, cut, plan, advances ?_ ?_, small, trace⟩
  · intro xs m
    apply live
    change b.plan = _ at plan
    rw [plan]
    exact List.mem_append_left _ m
  · rw [Nat.zero_add, ← List.length_append, flat]

end LeafPass

-- The existing climb counter selects the next supply. Induct on the
-- frontier size instead. Its initial value also suffices for the counter.
private theorem descend (level : Level.Law) {c : Config} (place : Supplies)
    (support : Supported c) (rank : Nat) {n : Nat} {xs : List Arm}
    {d : Directory} {s : Store} (size : xs.length = rank)
    (free : Disjoint d) (base : Present c s d) (live : Level.Live c xs)
    (bound : rank ≤ n) (space : Space c place n xs d) :
    Root c d s xs (climb c place n xs) := by
  induction rank using Nat.strongRecOn generalizing n xs d s with
  | ind rank ih =>
    cases n with
    | zero =>
      have pos := List.length_pos_iff.mpr live.one
      rw [size] at pos
      exact False.elim (Nat.not_le_of_lt pos bound)
    | succ n =>
      rw [climb]
      by_cases many : 1 < xs.length
      · rw [ite_eq_left many]
        let ⟨grant, later⟩ := space many
        let ⟨_, checked, valid, less⟩ := Level.progress level c d s xs (place n)
          support free base live many grant
        obtain ⟨db, step⟩ := next checked
        refine .step (place n) many (pack level _ (Level.inputs live many)) less
          grant step ?_
        rw [size] at less
        exact ih _ less rfl step.2.2.2 step.2.2.1 valid
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le less bound)) later
      · rw [ite_eq_right many]
        obtain ⟨x, eq, _⟩ := single live many
        rw [eq]
        exact .done x

theorem root (level : Level.Law) {c : Config} {d : Directory} {s : Store}
    {xs : List Arm} {place : Supplies} (support : Supported c)
    (free : Disjoint d) (base : Present c s d) (live : Level.Live c xs)
    (space : Space c place xs.length xs d) :
    Root c d s xs (climb c place xs.length xs) :=
  descend level place support xs.length rfl free base live (Nat.le_refl _) space

theorem empty (b : Batch) (h : b.entries = []) : Empty b := by
  refine .call rfl (.no rfl ?_ (.cut ⟨rfl, _, rfl⟩))
  change ¬0 < b.entries.length
  rw [h]
  exact Nat.lt_irrefl _

theorem rejected (b : Batch) (e : Data) (live : b.entries ≠ []) : Rejected b e := by
  have pos := List.length_pos_iff.mpr live
  cases b with
  | mk c entries sep first higher add source =>
    cases source <;>
      exact .call rfl (.yes rfl pos (.jump rfl (.jump rfl (.jump rfl (.jump rfl
        (.yes rfl rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
        (.jump rfl (.jump rfl (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))))))))))))))

theorem law (pages : PageLog.Law) (level : Level.Law)
    (greedy : Packing.GreedyLaw) (replacement : Packing.ReplacementLaw) : Law := by
  refine ⟨?_, rejected, empty⟩
  intro b d s h supplied
  let ⟨grant, funded, space⟩ := supplied
  let ⟨flat, sized, _⟩ := replacement b.c b.entries h.sizes
  let ⟨call, live, written⟩ := compact replacement h grant
  obtain ⟨mid, ready⟩ := next written
  have old := beforePath h grant ready
  have unique : (visited b.below).Nodup :=
    (List.sublist_append_right _ _).nodup h.distinct
  let ⟨stages, safe, middle, _⟩ := walkAt (fs := b.below) (i := 0) pages level
    h.supported ready.2.2.2 ready.2.2.1 old unique live funded
  obtain ⟨top, step⟩ := next middle
  have built := root level h.supported step.2.2.2 step.2.2.1 safe.1 space
  obtain ⟨audit, checked, x, one, installed, recorded⟩ :=
    SpliceRun.law pages level greedy replacement b d s h supplied
  obtain ⟨db, done⟩ := next checked
  have rows : ∀ xs, xs ∈ b.plan → xs ≠ [] := fun xs m => (sized xs m).1
  exact ⟨audit, LeafPass.runs rows call, flat, leaves b.first 0 b.plan rows,
    spine level stages, ⟨mid, top, ready, step, built⟩,
    x, db, one, installed, done, recorded⟩

end TreeFlow.SpliceRun.Progress
