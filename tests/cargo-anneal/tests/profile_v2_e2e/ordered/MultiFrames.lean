-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiModelSpec
import Init.Data.List.Pairwise

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

private theorem skip {d k l} (h : clean d k l) (r) :
    atKey k (l ++ r) = atKey k r := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ne := (h e (.head _)).1
    cases e with
    | mk q xs =>
      rw [List.cons_append, atKey, ite_eq_right ne]
      exact ih (fun x member => h x (.tail _ member))

private theorem other {q k : Bytes} (ne : q ≠ k) (l r : Rows) (xs) :
    atKey q (l ++ slot k xs r) = atKey q (l ++ r) := by
  induction l with
  | nil =>
    cases xs with
    | nil => rfl
    | cons x xs => exact ite_eq_right ne
  | cons e l ih =>
    cases e
    rw [List.cons_append, List.cons_append, atKey, atKey, ih]

private theorem total (l r : Rows) : pairs (l ++ r) = pairs l + pairs r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons e l ih =>
    cases e
    rw [List.cons_append, pairs, pairs, ih, Nat.add_assoc]

-- Split and join at a known cut by induction. This keeps the
-- ordered proof independent of Quot.sound.
private theorem acrossCut {d : Bytes → Bytes → Prop} {l r : List Bytes} :
    (l ++ r).Pairwise d ↔ l.Pairwise d ∧ r.Pairwise d ∧
      ∀ x, x ∈ l → ∀ y, y ∈ r → d x y := by
  induction l with
  | nil =>
    exact ⟨fun h => ⟨.nil, h, fun _ e => nomatch e⟩, fun h => h.2.1⟩
  | cons x l ih =>
    rw [List.cons_append, List.pairwise_cons, ih, List.pairwise_cons]
    constructor
    · intro h
      refine ⟨⟨fun y m => h.1 y (List.mem_append.mpr (.inl m)), h.2.1⟩, h.2.2.1, ?_⟩
      intro a ha b hb
      cases ha with
      | head => exact h.1 b (List.mem_append.mpr (.inr hb))
      | tail _ m => exact h.2.2.2 _ m _ hb
    · intro h
      refine ⟨?_, h.1.2, h.2.1, fun a m => h.2.2 a (.tail _ m)⟩
      intro y hy
      cases List.mem_append.mp hy with
      | inl m => exact h.1.1 y m
      | inr m => exact h.2.2 x (.head _) y m

theorem frames : Frames := by
  intro c d k p xs sorted
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun _ ne => other ne p.l p.r xs⟩
  · unfold Place.rows
    rw [List.map_append]
    cases xs with
    | cons => exact p.order
    | nil =>
      have h := acrossCut.mp p.order
      exact acrossCut.mpr ⟨h.1, (List.pairwise_cons.mp h.2.1).2,
        fun a ha b hb => h.2.2 a ha b (.tail _ hb)⟩
  · intro e mem
    cases List.mem_append.mp mem with
    | inl h => exact (p.left _ h).2
    | inr h =>
      cases xs with
      | nil => exact (p.right _ h).2
      | cons x xs =>
        change e ∈ (k, x :: xs) :: p.r at h
        cases h with
        | head => exact ⟨List.cons_ne_nil _ _, sorted⟩
        | tail _ tail => exact (p.right _ tail).2
  · unfold Place.rows
    rw [skip p.left]
    cases xs with
    | nil => exact (List.append_nil p.r ▸ skip p.right [])
    | cons => exact ite_eq_left rfl
  · unfold Place.rows
    rw [total, Nat.add_assoc]
    cases xs with
    | nil => rw [List.length_nil, Nat.zero_add]; rfl
    | cons => rfl

private theorem placed {d l r v} (cut : Split d l r v) : (l ++ v :: r).Pairwise d.lt := by
  have h := acrossCut.mp cut.1
  refine acrossCut.mpr ⟨h.1, List.pairwise_cons.mpr ⟨cut.2.2.1, h.2.1⟩, ?_⟩
  intro x member y atRight
  cases atRight with
  | head => exact cut.2.1 _ member
  | tail _ tail => exact h.2.2 _ member _ tail

private theorem added (l r : List Bytes) (v x) :
    x ∈ l ++ v :: r ↔ x = v ∨ x ∈ l ++ r := by
  rw [List.mem_append, List.mem_cons, List.mem_append]
  exact or_left_comm

theorem effects {c d k l r v} (p : Place c d k) (cut : Split d l r v) :
    let xs := l ++ r
    let ys := l ++ v :: r
    Exact p xs ∧ Exact p ys ∧ v ∉ xs ∧ v ∈ ys ∧
    (∀ x, x ∈ ys ↔ x = v ∨ x ∈ xs) ∧
    pairs (p.rows ys) = pairs (p.rows xs) + 1 ∧
    xs.length ≤ pairs (p.rows xs) := by
  have old := frames _ _ _ p _ cut.1
  have new := frames _ _ _ p _ (placed cut)
  refine ⟨old, new, cut.2.2.2, (added ..).mpr (.inl rfl), added _ _ _, ?_, ?_⟩
  · rw [new.2.2.1, old.2.2.1, List.length_append, List.length_append,
      List.length_cons, Nat.add_succ, Nat.add_succ, Nat.succ_add]
  · rw [old.2.2.1]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

end TableProgress.Multi.Map
