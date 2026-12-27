-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryFeedSpec
import Init.Data.List.Lemmas

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete

variable {a : Source} {x : Slot} {i : Nat} {b : Bool} {es : List Event}

private def phase (b : Bool) (a : Source) (x : Slot) :=
  Before (Path.insert b) 199 0 (values a x)

private def inLoop (b : Bool) (a : Source) (x : Slot) (i : Nat) :=
  phase b a x 177 (Dispatch.pack (values a x ++ [(364, .range i (n a))]))

private def after (b : Bool) (a : Source) (x : Slot) :=
  phase b a x 199 (Dispatch.pack (values a x))

private theorem keep (kv : Entry) (more : i < n a) (ne : i ≠ x.i)
    (rest : inLoop b a x (i + 1) es) :
    inLoop b a x i (get a i kv :: key kv :: val kv :: push kv :: es) := by
  cases x with
  | mk j found right own =>
    cases found with
    | false =>
      cases b <;> exact .more rfl more (.jump rfl (.no rfl ne (.jump rfl
        (.jump rfl (.call rfl
        (.jump rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 4, 5, 13, 19, 20, 348, 364] (rest)))))))))))))
    | true =>
      cases b <;> exact .more rfl more (.jump rfl (.no rfl ne (.jump rfl
        (.jump rfl (.yes rfl ne
        (.jump rfl (.call rfl (.jump rfl (.call rfl (.call rfl (.call rfl
        (.jump rfl (.jump rfl
        (.trim [1, 2, 4, 5, 13, 19, 20, 348, 364] (rest)))))))))))))))

private theorem front (l : List Entry) (pos : i + l.length = x.i) (bound : x.i ≤ n a)
    (rest : inLoop b a x x.i es) : inLoop b a x i (collect a i l ++ es) := by
  induction l generalizing i with
  | nil => exact (show i = x.i from pos) ▸ rest
  | cons kv l ih =>
    have next : i + 1 + l.length = x.i := by
      rw [Nat.add_right_comm]
      exact pos
    have lt := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq next))
    exact keep kv (Nat.lt_of_lt_of_le lt bound) (Nat.ne_of_lt lt) (ih next)

private theorem back (ys : List Entry) (lt : x.i < i) (len : i + ys.length = n a)
    (rest : after b a x es) :
    inLoop b a x i (collect a i ys ++ count a :: es) := by
  induction ys generalizing i with
  | nil =>
    have endPos : i = n a := len
    have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le lt (Nat.le_of_eq endPos))
    have endLoop := Nat.le_of_eq endPos.symm
    cases b <;> exact .stop rfl endLoop (.jump rfl (.call rfl (.no rfl ne
      (.jump rfl
      (.trim [1, 2, 4, 5, 13, 19, 20, 348] (rest))))))
  | cons kv ys ih =>
    have next : i + 1 + ys.length = n a := by
      rw [Nat.add_right_comm]
      exact len
    have more := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq next))
    exact keep kv more (Nat.ne_of_gt lt) (ih (Nat.lt_succ_of_lt lt) next)

private theorem atLast (endPos : x.i = n a) (rest : after b a x es) :
    inLoop b a x x.i (count a :: push (a.k, a.v) :: es) := by
  have endLoop := Nat.le_of_eq endPos.symm
  cases b <;> exact .stop rfl endLoop (.jump rfl (.call rfl
    (.yes rfl endPos.symm (.call rfl
    (.jump rfl (.trim [1, 2, 4, 5, 13, 19, 20, 348] (rest)))))))

private theorem middle (ys : List Entry) (more : x.i < n a)
    (len : Rebuild.advance x + ys.length = n a) (rest : after b a x es) :
    inLoop b a x x.i (push (a.k, a.v) ::
      (collect a (Rebuild.advance x) ys ++ count a :: es)) := by
  cases x with
  | mk i found right own =>
    cases found with
    | true =>
      have same : i = i := rfl
      cases b <;> exact .more rfl more (.jump rfl (.yes rfl same (.call rfl
        (.jump rfl (.jump rfl
        (.no rfl (fun h => h rfl) (.jump rfl (.jump rfl
        (.trim [1, 2, 4, 5, 13, 19, 20, 348, 364]
          (back ys (Nat.lt_succ_self i) len rest))))))))))
    | false =>
      cases ys with
      | nil => exact False.elim (Nat.ne_of_lt more len)
      | cons kv ys =>
        have next : i + 1 + ys.length = n a := by
          rw [Nat.add_right_comm]
          exact len
        cases b <;> exact .more rfl more (.jump rfl (.yes rfl rfl (.call rfl
          (.jump rfl (.jump rfl
          (.call rfl (.jump rfl (.call rfl (.call rfl (.call rfl
          (.jump rfl (.jump rfl
          (.trim [1, 2, 4, 5, 13, 19, 20, 348, 364]
          (back ys (Nat.lt_succ_self i) next rest))))))))))))))

private theorem fill (l ys : List Entry) (pos : l.length = x.i)
    (len : Rebuild.advance x + ys.length = n a) (rest : after b a x es) :
    inLoop b a x 0 (feed a x l ys ++ es) := by
  have le : x.i ≤ Rebuild.advance x := by
    unfold Rebuild.advance
    cases x.found
    · exact Nat.le_refl _
    · exact Nat.le_succ _
  have bound := Nat.le_trans le (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_of_eq len))
  unfold feed
  rw [List.append_assoc]
  refine front l ((Nat.zero_add _).trans pos) bound ?_
  by_cases last : x.i = n a
  · rw [ite_eq_left last]
    exact atLast last rest
  rw [ite_eq_right last, List.cons_append, List.append_assoc]
  exact middle _ (Nat.lt_of_le_of_ne bound last) len rest

theorem filled (b : Bool) (l ys : List Entry) (ok : LeafCall.Checked a)
    (pos : l.length = x.i) (len : Rebuild.advance x + ys.length = n a) :
    Filled b a x l ys := by
  have add := Nat.not_le_of_lt ok.1
  have stop : after b a x [] := by
    cases b <;> exact .cut ⟨rfl, _, _, rfl, rfl, rfl⟩
  have next := fill l ys pos len stop
  rw [List.append_nil] at next
  cases b <;> refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  all_goals exact .call rfl (.check rfl add (.call rfl (.call rfl (.call rfl
    (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 4, 5, 13, 19, 20, 348, 364] next))))))))

end Direct.AtLeaf
