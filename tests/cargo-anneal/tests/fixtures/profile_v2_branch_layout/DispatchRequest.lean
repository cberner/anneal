-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchPortSpec

namespace Dispatch
open Spec BuildMir

theorem grantLaw : PortLaw := by
  intro a n h
  let ⟨accept, room, cap⟩ := h
  have fit := Nat.lt_of_le_of_lt room cap
  have bound := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) room)
  have more := Nat.not_lt_of_ge (Nat.le_sub_of_add_le
    ((Nat.add_comm _ n).symm ▸ room))
  have add := Nat.not_le_of_gt (Nat.lt_trans fit (by decide : 2 ^ 63 < 2 ^ 64))
  refine ⟨?_, ?_, ?_, Nat.le_add_right _ _, fit⟩
  · unfold Trace
    refine .no rfl accept (.no rfl bound (.check rfl bound (.no rfl more ?_)))
    refine .check rfl add (.jump rfl (.check rfl (Nat.le_refl _) (.jump rfl (.done rfl rfl))))
  · unfold Trace
    exact .call rfl (.done rfl rfl)
  · unfold Trace
    exact .jump rfl (.done rfl rfl)

private theorem left {x y : Nat} (h : x + y < 2 ^ 64) : x < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h

private theorem right {x y : Nat} (h : x + y < 2 ^ 64) : y < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h

-- Split tests size their input before checking the on-disk count
-- limit. The arithmetic proof also covers those larger inputs.
theorem measureLeaf (c : Config) (n bytes : Nat)
    (_count : n < 2^64) (fit : keyStart c n + bytes < 2 ^ 64) :
    LeafRequest c n bytes := by
  cases c with
  | mk pageSize k v lt =>
    unfold LeafRequest Trace
    have build : ∀ p, p < 2 ^ 64 → ¬2 ^ 64 ≤ p :=
      fun _ h => Nat.not_le_of_gt h
    cases k <;> cases v <;>
      simp only [keyStart, offsetBytes, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ite_false, ite_true, Nat.add_zero, Nat.mul_comm 4 n]
        at fit ⊢
    · have mul := build _ (right (left fit))
      have first := build _ (left (left fit))
      have second := build _ (left fit)
      have total := build _ fit
      refine .jump rfl (.jump rfl (.jump rfl (.check rfl mul (.check rfl first (.jump rfl (.jump rfl (.jump rfl (.jump rfl ?_))))))))
      exact .check rfl mul (.check rfl second (.jump rfl (.check rfl total (.done rfl rfl))))
    · have mul := build _ (right (left fit))
      have first := build _ (left fit)
      have total := build _ fit
      refine .jump rfl (.jump rfl (.jump rfl (.check rfl mul (.check rfl first (.jump rfl (.jump rfl ?_))))))
      exact .jump rfl (.jump rfl (.check rfl total (.done rfl rfl)))
    · have mul := build _ (right (left fit))
      have second := build _ (left fit)
      have total := build _ fit
      refine .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl ?_)))))
      exact .check rfl mul (.check rfl second (.jump rfl (.check rfl total (.done rfl rfl))))
    · have total := build _ fit
      exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.check rfl total (.done rfl rfl)))))))

theorem leafRequest (c : Config) (n bytes : Nat) (count : n ≤ 65535)
    (fit : keyStart c n + bytes < 2^64) : LeafRequest c n bytes :=
  measureLeaf c n bytes (Nat.lt_of_le_of_lt count (by decide)) fit

private theorem branchCount {n : Nat} (h : 24 * (n + 1) < 2 ^ 64) :
    ¬2 ^ 64 ≤ n + 1 :=
  Nat.not_le_of_gt (Nat.lt_of_le_of_lt
    (by
      have m := Nat.mul_le_mul_right (n + 1) (by decide : 1 ≤ 24)
      rw [Nat.one_mul] at m
      exact m) h)

theorem branchRequest (w : Option Nat) (n bytes : Nat)
    (fit : branchSize n bytes w.isSome < 2 ^ 64) :
    BranchRequest w n bytes := by
  refine ⟨?_, .done rfl rfl⟩
  unfold Trace
  have constant : ¬2 ^ 64 ≤ 8 + 16 := by decide
  unfold branchSize at fit ⊢
  rw [Nat.add_comm _ bytes] at fit ⊢
  have total := Nat.not_le_of_gt fit
  cases w with
  | none =>
    have child := right (left (right fit))
    have count := branchCount child
    have mul := Nat.not_le_of_gt child
    have head := Nat.not_le_of_gt (left (right fit))
    have table := Nat.not_le_of_gt (right (right fit))
    have base := Nat.not_le_of_gt (right fit)
    refine .jump rfl (.jump rfl (.call rfl (.jump rfl (.check rfl constant (.check rfl count ?_)))))
    refine .check rfl mul (.check rfl head (.jump rfl (.check rfl table ?_)))
    exact .check rfl base (.check rfl total (.jump rfl (.done rfl rfl)))
  | some k =>
    have child := right (left (right fit))
    have count := branchCount child
    have mul := Nat.not_le_of_gt child
    have head := Nat.not_le_of_gt (left (right fit))
    refine .jump rfl (.jump rfl (.call rfl (.jump rfl (.check rfl constant (.check rfl count ?_)))))
    exact .check rfl mul (.check rfl head (.check rfl total (.jump rfl (.done rfl rfl))))

theorem requests : RequestLaw := ⟨leafRequest, branchRequest⟩

end Dispatch
