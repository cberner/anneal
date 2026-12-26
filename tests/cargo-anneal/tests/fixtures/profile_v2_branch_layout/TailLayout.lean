-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TailSum
import GreedyFill
import SpliceLeaves
import BuilderLimit

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {all xs a b : List Entry}
  {front groups : List (List Entry)} {i j : Nat} {out : Data}
  {rest : List Event}

theorem twoLast {α} (xs : List α) (x y : α) :
    let zs := xs ++ [x, y]
    2 ≤ zs.length ∧ zs[zs.length - 1]? = some y ∧ zs[zs.length - 2]? = some x := by
  intro zs
  have len : zs.length = xs.length + 2 := List.length_append
  have last : xs.length + 2 - 1 = xs.length + 1 := Nat.add_sub_cancel (xs.length + 1) 1
  rw [len, last, Nat.add_sub_cancel]
  unfold zs
  rw [List.getElem?_append_right
    (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  exact ⟨Nat.le_add_left _ _, rfl, rfl⟩

theorem tailAt {α} (front : List (List α)) (a b : List α) :
    let rs := ranges 0 (front ++ [a,b])
    let start := front.flatten.length
    let i := start + a.length
    2 ≤ rs.length ∧ rs[rs.length - 1]? = some (.range i (i + b.length)) ∧
      rs[rs.length - 2]? = some (.range start i) := by
  dsimp only
  rw [rangeApp, Nat.zero_add, ranges, ranges, ranges]
  exact twoLast _ _ _

theorem shortPlan (few : groups.length < 2)
    (next : plannedLeaves c all groups [] out rest) :
    Trace body_117 (replacementArgs c all)
      (initialCalls c all (ranges 0 groups) ++ rest) out := by
  have lt : ¬2 ≤ (ranges 0 groups).length := by rw [rangeCount]; exact Nat.not_le_of_lt few
  refine .call rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.no rfl lt
    (.jump rfl (.trim [1, 3, 4, 5, 7, 8, 13] ?_)))))))
  exact next

theorem checkLast (safe : payload b < 2 ^ 64)
    (next : charged c all (ranges 0 (front ++ [a,b])) (front.flatten.length + a.length)
      (front.flatten.length + a.length + b.length) out (sparse c b) rest) :
    Trace body_117 (replacementArgs c all)
      (initialCalls c all (ranges 0 (front ++ [a,b])) ++
        (visits all b (front.flatten.length + a.length) ++ threshold c b :: rest)) out := by
  let ⟨yes, last, _⟩ := tailAt front a b
  have low := Nat.not_lt_of_ge (Nat.le_trans (by decide : 1 ≤ 2) yes)
  refine .call rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.yes rfl yes
    (.jump rfl (.check rfl low (.index rfl last (.jump rfl (.jump rfl
    (.jump rfl (.trim [1, 3, 4, 5, 7, 8, 13, 18, 26, 32] ?_))))))))))))
  exact measure b safe next

theorem whole (large : ¬sparse c b)
    (next : plannedLeaves c all groups [] out rest) :
    charged c all (ranges 0 groups) i j out (sparse c b) rest := by
  refine .no rfl large (.jump rfl (.jump rfl (.trim [1, 3, 4, 5, 7, 8, 13] ?_)))
  exact next

theorem cutTail (small : sparse c b) (ne : a ++ b ≠ [])
    (next : plannedLeaves c all front (a ++ b) out rest) :
    charged c all (ranges 0 (front ++ [a,b])) (front.flatten.length + a.length)
      (front.flatten.length + a.length + b.length) out (sparse c b)
      (.call Site.earlier [.vector (ranges 0 (front ++ [a,b]))]
        (.vector (ranges 0 front)) :: rest) := by
  let ⟨yes, _, second⟩ := tailAt front a b
  have low := Nat.not_lt_of_ge yes
  have tailEq : balancedRange front.flatten.length (a ++ b) =
      present (.range front.flatten.length
        (front.flatten.length + a.length + b.length)) := by
    rw [Nat.add_assoc, ← List.length_append]
    cases h : a ++ b with
    | nil => exact False.elim (ne h)
    | cons => rfl
  unfold plannedLeaves at next
  rw [tailEq] at next
  refine .yes rfl small (.jump rfl (.check rfl low (.index rfl second (.jump rfl
    (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 3, 4, 5, 7, 8, 13] ?_))))))))
  exact next

end TreeFlow.Packing

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {xs ys a b : List Entry}
  {front groups : List (List Entry)} {out : Data} {rest : List Event}

theorem lastPair {α} (xs : List α) (many : 2 ≤ xs.length) :
    ∃ front a b, xs = front ++ [a,b] := by
  induction xs with
  | nil => cases many
  | cons x xs ih =>
    cases xs with
    | nil => exact False.elim (Nat.lt_irrefl _ many)
    | cons y ys =>
      cases ys with
      | nil => exact ⟨[], x, y, rfl⟩
      | cons z zs =>
        obtain ⟨front, a, b, eq⟩ := ih (Nat.succ_le_succ (Nat.succ_le_succ
          (Nat.zero_le _)))
        exact ⟨x :: front, a, b, congrArg (List.cons x) eq⟩

theorem balancePair (c : Config) (front : List (List Entry)) (a b : List Entry) :
    Splice.balance c (front ++ [a,b]) = front ++ Splice.balance c [a,b] := by
  induction front with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, List.cons_append, ← ih]
    match xs with
    | [] => rfl
    | [y] => rfl
    | y :: z :: ys => rfl

def Decision (c : Config) (xs : List Entry) (groups front : List (List Entry))
    (tail : List Entry) (es : List Event) :=
  Tail c xs groups front tail es ∧
  front.flatten ++ tail = xs ∧
  (tail ≠ [] → 2 ≤ tail.length ∧ tail.length ≤ 131070) ∧
  Splice.balance c groups = front ++ divided tail ∧
  ∀ out rest, plannedLeaves c xs front tail out rest →
    Trace body_117 (replacementArgs c xs)
      (initialCalls c xs (ranges 0 groups) ++ (es ++ rest)) out

theorem decision (c : Config) (xs : List Entry) (pairs : Pairs xs) :
    let groups := Splice.leaves c [] xs
    ∃ front tail es, Decision c xs groups front tail es := by
  intro groups
  obtain ⟨eq, good⟩ := SpliceLeaves.greedy c [] xs (Nat.zero_le _)
    (fun many => by cases many)
  have flat : groups.flatten = xs := eq
  by_cases many : 2 ≤ groups.length
  · obtain ⟨front, a, b, h⟩ := lastPair groups many
    have valid : ∀ l, l ∈ front ++ [a,b] → l ≠ [] ∧ l.length ≤ 65535 := by
      intro l mem
      rw [← h] at mem
      exact (good l mem).1
    have left := valid a (List.mem_append.mpr (.inr (.head _)))
    have right := valid b (List.mem_append.mpr (.inr (.tail _ (.head _))))
    rw [h] at flat ⊢
    have same : front.flatten ++ (a ++ b) = xs := by
      rw [List.flatten_append, List.flatten_cons, List.flatten_cons,
        List.flatten_nil, List.append_nil] at flat
      exact flat
    have rows : Pairs b := fun x m => pairs x (same ▸
      List.mem_append.mpr (.inr (List.mem_append.mpr (.inr m))))
    have size := BuilderLimit.requests.1 c b rows (Nat.le_trans right.2 (by decide))
    have safe : payload b < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) size) (by decide)
    cases Nat.lt_or_ge (leafSize c b) (Nat.div c.pageSize 3) with
    | inl small =>
      have length : 2 ≤ (a ++ b).length ∧ (a ++ b).length ≤ 131070 := by
        rw [List.length_append]
        exact ⟨Nat.add_le_add (List.length_pos_iff.mpr left.1)
          (List.length_pos_iff.mpr right.1), Nat.add_le_add left.2 right.2⟩
      have ne := List.length_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) length.1)
      refine ⟨front, a ++ b, _, .split front a b small, same, fun _ => length, ?_, ?_⟩
      · rw [balancePair, Splice.balance, ite_eq_left small,
          divided, ite_eq_right (by intro e; exact ne (List.isEmpty_iff.mp e))]
        rfl
      · intro out rest next
        rw [List.append_assoc]
        exact checkLast safe (cutTail small ne next)
    | inr large =>
      have no := Nat.not_lt_of_ge large
      refine ⟨front ++ [a,b], [], _, .keep front a b no,
        (List.append_nil _).trans flat, fun ne => False.elim (ne rfl), ?_, ?_⟩
      · rw [balancePair, Splice.balance, ite_eq_right no]
        exact (List.append_nil _).symm
      · intro out rest next
        rw [List.append_assoc]
        exact checkLast safe (whole no next)
  · have few := Nat.lt_of_not_ge many
    refine ⟨groups, [], [], .short few, (List.append_nil _).trans flat,
      fun ne => False.elim (ne rfl), ?_, fun _ _ => shortPlan few⟩
    change Splice.balance c groups = groups ++ []
    rw [List.append_nil]
    match groups with
    | [] => rfl
    | [a] => rfl
    | a :: b :: tail => exact False.elim (Nat.not_lt_of_ge
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) few)

end TreeFlow.Packing
