-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiInlineSpec
import MultiFree
import Init.RCases

namespace TableProgress
open Dispatch TableApi

theorem Writes.returns {m vs es v self} (proof : Writes m vs es v self) :
    Returns m vs es v := by
  refine ⟨proof.1, ?_⟩
  have path := proof.2
  clear proof
  generalize init vs = s at path ⊢
  generalize 0 = pc at path ⊢
  generalize State.mk (es.map TableApi.Event.result) [] = before at path ⊢
  induction path with
  | same eq _ ih => exact .same eq ih
  | done n ret _ => exact .done n ret
  | more n step _ ih => exact .more n step ih
  | yes n step guard _ ih => exact .yes n step guard ih
  | no n step guard _ ih => exact .no n step guard ih

end TableProgress

namespace TableProgress.Multi
open Spec Dispatch Point TableApi

theorem count (p inner n) : metadata (values p inner n) n :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem finished (p inner n) : Finished p inner n :=
  ⟨count _ _ _, freeLaw.1 _ _ _⟩

private theorem empty (p l i d) : AtEnd p d (window l i i) := by
  have stop : bias + i - 1 < bias + i :=
    Nat.sub_lt (Nat.lt_add_right i (by decide : 0 < bias)) (by decide)
  rcases p with ⟨pages, a, b, c⟩
  cases d <;> cases pages <;>
    exact ⟨⟨rfl, .yes 1 rfl stop (.done 3 rfl rfl)⟩, count _ _ _,
      ⟨rfl, .done 20 rfl rfl⟩, ⟨rfl, .done 6 rfl rfl⟩⟩

private theorem inlineRow (p : Pool) (d w after n g) :
    yields p (inlineState w) (inlineState after) d n
      [⟨leafCall d, [w], .fields [present g, after]⟩] g := by
  rcases p with ⟨pages, a, b, c⟩
  cases d <;> cases pages <;>
    exact ⟨count _ _ _, ⟨rfl, .no 20 rfl (Nat.not_lt_of_ge (Nat.succ_pos n))
      (.done 5 rfl rfl)⟩, ⟨rfl, .done 6 rfl rfl⟩⟩

private theorem room {i : Nat} (small : i < bias) : bias + i < 2 ^ 64 :=
  Nat.add_lt_add_left small bias

private theorem front (p l lo hi n g) (lt : lo < hi) (small : hi < bias) :
    AtIndex p .front (window l lo hi) (window l (lo + 1) hi) lo n g := by
  have live : bias + lo ≤ bias + hi - 1 := Nat.le_sub_one_of_lt (Nat.add_lt_add_left lt _)
  have fits : bias + lo + 1 < 2 ^ 64 := room (Nat.lt_of_le_of_lt lt small)
  exact ⟨⟨rfl, .no 1 rfl (Nat.not_lt_of_ge live)
    (.no 1 rfl (Nat.not_le_of_gt fits)
      (.no 1 rfl (Nat.not_lt_of_ge (Nat.succ_pos _)) (.done 8 rfl rfl)))⟩,
    inlineRow _ _ _ _ _ _⟩

private theorem back (p l lo hi n g) (lt : lo < hi) (small : hi < bias) :
    AtIndex p .back (window l lo hi) (window l lo (hi - 1)) (hi - 1) n g := by
  cases hi with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ j =>
    have live := Nat.add_le_add_left (Nat.le_of_lt_succ lt) bias
    have pos : 1 ≤ bias + j := Nat.lt_add_right j (by decide : 0 < bias)
    have fits := room (Nat.lt_of_succ_lt small)
    have eq := Nat.sub_add_cancel pos
    refine ⟨?_, inlineRow _ _ _ _ _ _⟩
    have call : Writes .inlineBack [window l lo (j + 1)]
        [⟨.tryIndex, [.word (bias + j - 1 + 1)], Point.ok (.word j)⟩,
         ⟨.keyAt, [window l lo j, .word j], present g⟩] (present g) (window l lo j) :=
      ⟨rfl, .no 1 rfl (Nat.not_lt_of_ge live) (.no 1 rfl (Nat.not_lt_of_ge pos)
        (.no 1 rfl (Nat.not_le_of_gt (eq.symm ▸ fits : bias + j - 1 + 1 < 2 ^ 64))
          (.done 8 rfl rfl)))⟩
    rw [eq] at call
    exact call

theorem inlineLaw : InlineLaw := by
  intro p l key lo hi valid small ds
  induction ds generalizing lo hi with
  | nil => exact .stop (finished _ _ _)
  | cons d ds ih =>
    cases Nat.eq_or_lt_of_le valid with
    | inl eq => subst hi; exact .done d (empty _ _ _ _) (ih _ _ valid small)
    | inr lt =>
      cases d with
      | front => exact .front lt (front _ _ _ _ _ _ lt small) (ih _ _ lt small)
      | back =>
        exact .back lt (back _ _ _ _ _ _ lt small)
          (ih _ _ (Nat.le_sub_one_of_lt lt) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small))

end TableProgress.Multi
