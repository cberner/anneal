-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsSpace

@[expose] public section

namespace Insert.Space

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


private theorem member {y : Entry} (xs ys : List Entry) (e : Entry)
    (h : y ∈ xs ++ e :: ys) : y = e ∨ y ∈ xs ++ ys := by
  induction xs with
  | nil =>
    cases h with
    | head => exact .inl rfl
    | tail _ mem => exact .inr mem
  | cons x xs ih =>
    cases h with
    | head => exact .inr (.head _)
    | tail _ mem =>
      cases ih mem with
      | inl eq => exact .inl eq
      | inr rest => exact .inr (.tail _ rest)

private theorem appendOnly {xs ys : List Entry} {order : Nat} :
    (0 < order → (xs ++ ys).length ≤ xs.length) ↔ (0 < order → ys = []) := by
  rw [List.length_append]
  constructor
  · intro bound big
    have le := bound big
    cases ys with
    | nil => rfl
    | cons x ys => exact False.elim (Nat.not_lt_of_ge le
        (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)))
  · intro tail big
    rw [tail big]
    exact Nat.le_refl _

/-- For a well-formed insertion request the positive result is equivalent
to fitting *the entire new leaf*, plus redb's two independent restrictions
on the offset range and non-append insertions in higher-order pages. -/
theorem accepts {fmt : Layout} {raw : Bytes} {left right : List Entry} {e : Entry}
    (fits : LeafFits fmt raw (left ++ right))
    (key : widthOk fmt.keyWidth e.1) (value : widthOk fmt.valueWidth e.2) (order : Nat) :
    allowed (left ++ right).length order left.length raw.length (occupied fmt (left ++ right))
      (changeBytes fmt e.1.length e.2.length) = true ↔
      LeafFits fmt raw (left ++ e :: right) ∧
      occupied fmt (left ++ e :: right) ≤ 4294967295 ∧ (0 < order → right = []) := by
  rw [conditions (used := occupied fmt (left ++ right)) fits.2.2.2,← increase,← length,appendOnly]
  constructor
  · intro h
    have members : ∀ x, x ∈ left ++ e :: right →
        widthOk fmt.keyWidth x.1 ∧ widthOk fmt.valueWidth x.2 := by
      intro x m
      cases member left right e m with
      | inl same => rw [same]; exact ⟨key,value⟩
      | inr old => exact fits.2.2.1 x old
    have nonempty : left ++ e :: right ≠ [] := by
      intro nil
      have size := length left right e
      rw [nil] at size
      cases size
    exact ⟨⟨nonempty,h.1,members,h.2.2.2⟩,h.2.2.1,h.2.1⟩
  · intro h
    exact ⟨h.1.2.1,h.2.2,h.2.1,h.1.2.2.2⟩

/-- Rust's allocation bound and the pinned MAX_PAIR_LENGTH (3 GiB +
768 MiB) suffice for all checked size additions, independently of
whether the result fits a 32-bit leaf offset. -/
theorem sum_safe {fmt : Layout} {used k v : Nat}
    (old : used < Nat.pow 2 63) (pair : k+v ≤ 4026531840) :
    Fits (used + changeBytes fmt k v) := by
  have laneBound (w : Option Nat) : lane w ≤ 4 := by
    cases w with
    | none => exact Nat.le_refl _
    | some _ => exact Nat.zero_le _
  have extra : changeBytes fmt k v ≤ 4026531840 + 4 + 4 :=
    Nat.add_le_add (Nat.add_le_add pair (laneBound _)) (laneBound _)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt old) extra) (by decide)

end Insert.Space
