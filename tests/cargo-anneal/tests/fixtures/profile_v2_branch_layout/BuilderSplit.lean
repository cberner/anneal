-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuilderBudgetSpec
import Tree

namespace BuilderSplit
open Spec

theorem leaf : BuilderBudget.LeafSplit := by
  intro c xs count room n i a b k v all
  let ⟨lo, hi⟩ := Tree.split_bounds xs count (Nat.div (payload xs) 2)
  let ⟨first, last, l, r⟩ := Tree.clamped room lo hi
  have ha : a.length = i := List.length_take_of_le (Nat.le_of_lt last)
  have hb : b.length = n - i := List.length_drop
  have rows : a ++ b = xs := List.take_append_drop i xs
  -- The right builder needs the remaining key bytes to locate its values
  -- and the remaining payload to size its allocation.
  have column (f : Entry → Bytes) :
      (xs.map f).flatten.length =
        (a.map f).flatten.length + (b.map f).flatten.length := by
    rw [← rows, List.map_append, List.flatten_append, List.length_append]
  have keys : all = k + (b.map Prod.fst).flatten.length := column Prod.fst
  have total : payload xs = k + v + payload b := by
    unfold payload
    rw [column Prod.fst, column Prod.snd, Nat.add_add_add_comm]
  refine ⟨first, last, ha, hb, ?_⟩
  unfold leafSize
  rw [ha, hb, keys, total, Nat.sub_sub, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left]
  exact ⟨l, r, Nat.le_add_right _ _, Nat.le_add_right _ _, rfl, rfl, rfl, rows⟩

theorem branch : BuilderBudget.BranchSplit := by
  intro c ps ks children count room n i a b left right k all
  let ⟨first, last⟩ := Tree.midpoint count
  have hi : i < ks.length := Nat.lt_trans (Nat.lt_succ_self i) last
  have ha : a.length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hb : b.length = n - (i + 1) := List.length_drop
  have fits : i ≤ 65535 := Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Nat.lt_succ_of_le room))
  -- After promotion the right side has at most as many keys as the left.
  have small : n - (i + 1) ≤ i := by
    apply Nat.sub_le_iff_le_add.mpr
    have upper := Nat.lt_div_mul_add (a := n) (by decide : 0 < 2)
    rw [Nat.mul_two] at upper
    rw [← Nat.add_assoc]
    exact Nat.le_of_lt_succ upper
  have hl : left.length = i + 1 := by
    apply List.length_take_of_le
    rw [children]
    exact Nat.succ_le_succ (Nat.le_of_lt hi)
  have hr : right.length = n - (i + 1) + 1 := by
    change (ps.drop (i + 1)).length = _
    rw [List.length_drop, children, Nat.succ_sub_succ_eq_sub, ← Nat.sub_sub,
      Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)]
  let sep := ks[i]
  have split : ks = a ++ sep :: b := by
    have whole := List.take_append_drop i ks
    rw [List.drop_eq_getElem_cons hi] at whole
    exact whole.symm
  have bytes : all = k + sep.length + b.flatten.length := by
    change ks.flatten.length = _
    rw [split, List.flatten_append, List.flatten_cons, List.length_append,
      List.length_append, Nat.add_assoc]
  refine ⟨first, hi, ha, hb.trans (Nat.sub_sub n i 1).symm, ?_⟩
  rw [ha, hb]
  refine ⟨fits, Nat.sub_pos_of_lt last, Nat.le_trans small fits, hl, hr,
    List.take_append_drop _ _, sep, List.getElem?_eq_getElem hi, split, ?_, ?_⟩
  · rw [bytes]
    exact Nat.le_add_right _ _
  · unfold BranchBuild.size
    rw [hb, bytes, Nat.sub_sub, Nat.sub_sub, Nat.add_sub_cancel_left]

end BuilderSplit
