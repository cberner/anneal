-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceWrites

namespace TreeEdit.Flush
open Spec PageLog TreeFlow SpliceRun Splice

def Upper (c : Config) (xs : List Entry) (k : Bytes) :=
  ∀ x, x ∈ xs → x.1 = k ∨ c.lt x.1 k

-- Only the overall rightmost arm can carry a raised bound upward.
-- When present it is the actual greatest key. When absent every old
-- upper bound still works. Internal cuts may use shorter separators.
def Carry (c : Config) (old rows : List Entry) : Option Bytes → Prop
  | some k => Upper c rows k ∧ ∃ x, x ∈ rows ∧ x.1 = k
  | none => ∀ k, Upper c old k → Upper c rows k

variable {c : Config} {d : Directory} {gs : Packing.Supply} {i h : Nat}
  {xs : List Arm} {old rows : List Entry} {pick : Spec.Separator}

theorem tailCons (x : Arm) (live : xs ≠ []) :
    Level.right (x :: xs) = Level.right xs :=
  tailArm [x] live

theorem leafGroups {plan : List (List Entry)} (tr : Transitive c)
    (sep : Separates c pick) (asc : ordered c plan.flatten)
    (live : plan.flatten ≠ []) (sized : Packing.Sized plan)
    (visible : Visible d (Packing.writes gs i plan)) :
    let made := (Packing.stamps pick gs i plan).map stem
    Group c d 0 made plan.flatten ∧
    (Level.right made).k = some (Packing.lastOf plan.flatten).1 := by
  induction plan generalizing i with
  | nil => exact False.elim (live rfl)
  | cons chunk more ih =>
    have ne := (sized _ (.head _)).1
    have leaf : At c d [] 0 (gs i).p chunk :=
      At.leaf (visible _ (.head _)) (fun m => nomatch m) ne
    rw [List.flatten_cons] at asc ⊢
    rw [Packing.stamps, List.map_cons]
    cases more with
    | nil =>
      rw [List.flatten_nil, List.append_nil]
      exact ⟨single _ leaf, rfl⟩
    | cons front rest =>
      have next : (front :: rest).flatten ≠ [] := by
        rw [List.flatten_cons]
        exact fun bad => (sized _ (.tail _ (.head _))).1
          (List.append_eq_nil_iff.mp bad).1
      let ⟨tail, last⟩ := ih (i := i + 1)
        (List.Pairwise.sublist (List.sublist_append_right _ _) asc)
        next (fun _ m => sized _ (.tail _ m)) (fun _ m => visible _ (.tail _ m))
      have boundary : Boundary pick chunk (front :: rest).flatten
          (Packing.bound pick (Packing.lastOf chunk)
            (front :: rest).flatten) := by
        intro x y hx hy
        unfold Packing.lastOf
        rw [hx]
        cases eq : (front :: rest).flatten with
        | nil => exact False.elim (next eq)
        | cons z zs =>
          rw [eq] at hy
          cases hy
          rfl
      refine ⟨tail.push tr leaf (boundary.between tr sep asc ne next), ?_⟩
      rw [tailCons _ tail.live, last]
      unfold Packing.lastOf
      rw [List.getLast?_append, List.getLast?_eq_some_getLast next]
      rfl

theorem planted {b : Batch} {s : Store} (input : b.Inputs d s)
    (tr : Transitive b.c) (sep : Separates b.c b.sep)
    (packing : Packing.ReplacementLaw) {e : Directory}
    (visible : Visible e b.requests) :
    Group b.c e 0 b.made b.entries ∧
    Carry b.c old b.entries (Level.right b.made).k := by
  let ⟨flat, sized, _⟩ := packing b.c b.entries input.sizes
  have eq : b.plan.flatten = b.entries := flat
  have asc := input.sizes.2.2.1
  let ⟨forest, last⟩ := leafGroups (plan := b.plan) (gs := b.first) (i := 0)
    tr sep (eq.symm ▸ asc) (eq.symm ▸ input.live) sized visible
  rw [eq] at forest last
  have atEnd := List.getLast?_eq_some_getLast input.live
  refine ⟨forest, ?_⟩
  unfold Batch.made Batch.leaves
  rw [last, Packing.lastOf, atEnd]
  exact ⟨Tree.through_last tr asc atEnd (.inl rfl),
    _, List.mem_of_getLast? atEnd, rfl⟩

theorem branchGroups {plan : List (List Arm)} (tr : Transitive c)
    (children : Group c d h plan.flatten rows)
    (sized : ∀ chunk, chunk ∈ plan → 2 ≤ chunk.length)
    (visible : Visible d (Level.writes gs i plan)) :
    Group c d (h + 1) (Level.promote gs i plan) rows ∧
    (Level.right (Level.promote gs i plan)).k =
      (Level.right plan.flatten).k := by
  induction plan generalizing i rows with
  | nil => exact False.elim (children.live rfl)
  | cons chunk more ih =>
    have branch : d (gs i).p =
        some (.branch (chunk.map Arm.p) (keys chunk)) := visible _ (.head _)
    rw [List.flatten_cons] at children ⊢
    rw [Level.promote]
    cases more with
    | nil =>
      rw [List.flatten_nil, List.append_nil] at children ⊢
      exact ⟨single _ (Forest.branch children branch (fun m => nomatch m)), rfl⟩
    | cons front rest =>
      have first : chunk ≠ [] := List.ne_nil_of_length_pos
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) (sized _ (.head _)))
      have next : (front :: rest).flatten ≠ [] := by
        rw [List.flatten_cons]
        have live := List.ne_nil_of_length_pos
          (Nat.lt_of_lt_of_le (by decide : 0 < 2) (sized _ (.tail _ (.head _))))
        exact fun bad => live (List.append_eq_nil_iff.mp bad).1
      obtain ⟨l, r, rfl, left, right, bound⟩ := children.cut tr first next
      let ⟨tail, last⟩ := ih (i := i + 1) right (fun _ m => sized _ (.tail _ m))
        (fun _ m => visible _ (.tail _ m))
      refine ⟨tail.push tr (Forest.branch left branch (fun m => nomatch m))
        bound, ?_⟩
      rw [tailCons _ tail.live, last, tailArm _ next]

theorem promote (tr : Transitive c) (pack : FillBounds.BranchRun c xs)
    (children : Group c d h xs rows)
    (visible : Visible d (Level.changes c xs gs)) :
    Group c d (h + 1) (Level.parents c xs gs) rows ∧
    (Level.right (Level.parents c xs gs)).k = (Level.right xs).k := by
  have eq : (Level.batches c xs).flatten = xs := pack.2.2.2.1
  let ⟨group, last⟩ := branchGroups (plan := Level.batches c xs)
    (gs := gs) (i := 0) tr (eq.symm ▸ children)
    (fun _ m => (pack.2.2.2.2.1 _ m).1) visible
  rw [eq] at last
  exact ⟨group, last⟩

theorem crowned {place : Supplies} {n : Nat} (tr : Transitive c)
    (runs : ∀ xs, 2 ≤ xs.length → FillBounds.BranchRun c xs)
    (children : Group c d h xs rows)
    (visible : Visible d (climb c place n xs).writes) :
    Group c d (h + growth c place n xs) (climb c place n xs).nodes rows := by
  induction n generalizing xs h with
  | zero => exact children
  | succ n ih =>
    rw [climb] at visible ⊢
    rw [growth]
    by_cases many : 1 < xs.length
    · rw [ite_eq_left many] at visible ⊢
      rw [ite_eq_left many, Nat.add_comm _ 1, ← Nat.add_assoc]
      exact ih (promote tr (runs _ many) children visible.split.1).1
        visible.split.2
    · rw [ite_eq_right many, ite_eq_right many]
      exact children

end TreeEdit.Flush
