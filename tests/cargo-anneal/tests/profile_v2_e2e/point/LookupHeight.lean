-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LookupSpec
import FieldBounds
import Init.Data.Nat.Lemmas

namespace Point
open Spec

-- Every branch has at least two nonempty children at the same
-- height. The length stored in the header bounds the height even
-- when every allocation uses the smallest possible fanout.
theorem capacity {c s h t} (tree : WellFormedTree c s h t) :
    2 ^ h ≤ t.rows.length := by
  induction h generalizing t with
  | zero => exact List.length_pos_iff.mpr tree.2.1
  | succ h ih =>
    let ⟨vs, ks, _, bytes, _, rows, _, _, kids⟩ := tree
    have two := Tree.branch_fanout bytes
    rw [List.length_map] at two
    cases vs with
    | nil => cases two
    | cons a rest =>
      cases rest with
      | nil => exact False.elim (Nat.not_succ_le_self 1 two)
      | cons b tail =>
        have ha := ih (kids a (.head _))
        have hb := ih (kids b (.tail _ (.head _)))
        rw [rows, Tree.contents_cons, Tree.contents_cons,
          List.length_append, List.length_append, Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add ha (Nat.le_trans hb (Nat.le_add_right _ _))

theorem height {c s h t} (tree : WellFormedTree c s h t)
    (fits : t.rows.length < 2 ^ 64) : h < 128 := by
  have below := Nat.lt_of_le_of_lt (capacity tree) fits
  apply Nat.lt_of_not_le
  intro tall
  have high : 2 ^ 64 ≤ 2 ^ h :=
    Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 64 ≤ 128) tall)
  exact (Nat.not_le_of_gt below) high

theorem presentRoot {c s h t} (tree : WellFormedTree c s h t) :
    ∃ image, s t.root = some image := by
  cases h with
  | zero =>
    let ⟨page, loaded, _⟩ := Fields.leaf_fields tree.2
    exact ⟨page, loaded⟩
  | succ _ =>
    let ⟨_, _, _, bytes, _, _, _, _, children⟩ := tree
    let ⟨page, loaded, _⟩ := Fields.branch_fields bytes (Decode.roots children)
    exact ⟨page, loaded⟩

end Point
