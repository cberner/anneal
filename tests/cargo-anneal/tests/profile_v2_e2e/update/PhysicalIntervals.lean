-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalSpec
import PhysicalBytes

namespace Update.Descent.Physical
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

open Machine.Payment Blocks

variable {σ τ : Type}

variable {fixed : Bool} {e : Engine σ} {a : Layout σ} {pos : σ → Nat}
    {i j k : Nat} {cuts : List (Nat × Nat)}

-- In reverse order, the end of the last child is the start
-- of the interval assigned to this frame.
inductive Joined : Nat → Nat → List (Nat × Nat) → Prop where
  | nil {i : Nat} : Joined i i []
  | cons {i j k : Nat} {xs} : Joined i j xs → Joined i k ((j, k) :: xs)

private theorem earlier (h : Joined j k cuts) (i : Nat) :
    Joined i k (cuts ++ [(i, j)]) := by
  induction h with
  | nil => exact .cons .nil
  | cons _ ih => exact .cons ih

theorem joined (path : List (σ × σ)) (i j : Nat) :
    Joined i j (windows fixed e a pos j i path).reverse := by
  induction path generalizing i with
  | nil => exact .cons .nil
  | cons t tail ih =>
    rw [windows]
    split
    · rw [List.reverse_cons]
      exact earlier (ih _) _
    · exact ih _

theorem combine {q : Schedule} (ij : i ≤ j) (jk : j ≤ k) :
    batch q i j ++ batch q j k = batch q i k := by
  unfold batch pending
  have eq : j - i + (k - j) = k - i := by
    apply Nat.add_left_cancel (n := i)
    rw [← Nat.add_assoc, Nat.add_sub_of_le ij, Nat.add_sub_of_le jk,
      Nat.add_sub_of_le (Nat.le_trans ij jk)]
  rw [← eq, joinTake, List.drop_drop, Nat.add_sub_of_le ij]

open Charges

private theorem twice (rs ps : List Request) (parts : List (List Request)) :
    prepend rs (prepend ps parts) = prepend (rs ++ ps) parts := by
  cases parts with
  | nil => rfl
  | cons => simp only [prepend, List.append_assoc]

theorem start {a : Adapter σ τ} {path : List (σ × σ)} {q : Schedule} :
    prepend (batch q i i) (groups fixed e a path) = groups fixed e a path := by
  have empty : batch q i i = [] := by rw [batch, Nat.sub_self, List.take_zero]
  rw [empty]
  cases path with
  | nil => rfl
  | cons =>
    rw [groups]
    split
    · rfl
    · rw [twice, List.nil_append]

theorem partition {a : Adapter σ τ} {z y : σ} {path : List (σ × σ)} {d : Nat}
    {h : History τ} {q : Schedule}
    (span : Segment e a.service d z y path)
    (moves : path.all (ordered pos) = true)
    (le : i ≤ pos z) :
    prepend (batch q i (pos z))
        (groups fixed e (report a q h pos) path) =
      (windows fixed e a.abi pos (pos y) i path).map
        (fun t => batch q t.1 t.2) := by
  induction span generalizing i with
  | @stop z y _ _ =>
    have up : pos z ≤ pos y := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp moves).1
    rw [groups, windows]
    change (prepend _ (if (capture fixed e a.abi (z, y)).isSome then
      batch q (pos z) (pos y) :: [[]] else
      prepend (batch q (pos z) (pos y)) [[]])) = _
    split
    · simp only [prepend, windows, List.map_cons, List.map_nil, combine le up]
      simp only [batch, Nat.sub_self, List.take_zero]
    · simp only [prepend, windows, List.append_nil, List.map_cons,
        List.map_nil, combine le up]
  | @more z w y path _ _ _ ih =>
    obtain ⟨step, rest⟩ := Bool.and_eq_true _ _ |>.mp moves
    have up : pos z ≤ pos w := of_decide_eq_true step
    rw [groups, windows]
    change (prepend _ (if (capture fixed e a.abi (z, w)).isSome then
      batch q (pos z) (pos w) :: groups fixed e (report a q h pos) path
      else prepend (batch q (pos z) (pos w))
        (groups fixed e (report a q h pos) path))) = _
    split
    · rw [prepend, combine le up, List.map_cons]
      have tail := ih rest (Nat.le_refl _)
      rw [← tail, start]
    · rw [twice, combine le up]
      exact ih rest (Nat.le_trans le up)

end Update.Descent.Physical
