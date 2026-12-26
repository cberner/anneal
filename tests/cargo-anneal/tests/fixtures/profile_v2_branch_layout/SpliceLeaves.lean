-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceSpec
import Tree

namespace SpliceLeaves
open Spec Splice

-- The pending leaf precedes the unread entries. A cut emits it and starts
-- the next leaf with the entry that would have exceeded a limit.
--
-- In both inductions, rewrite the list before reasoning about membership.
-- Splitting the conditional under the quantifier would use forall_congr,
-- which depends on quotient soundness.
theorem greedy (c : Config) (pending xs : List Entry)
    (count : pending.length ≤ 65535)
    (room : 1 < pending.length → leafSize c pending ≤ c.pageSize) :
    (leaves c pending xs).flatten = pending ++ xs ∧
    ∀ ys, ys ∈ leaves c pending xs →
      (ys ≠ [] ∧ ys.length ≤ 65535) ∧
      (1 < ys.length → leafSize c ys ≤ c.pageSize) := by
  induction pending, xs using leaves.induct c with
  | case1 pending =>
    cases pending with
    | nil => exact ⟨rfl, fun _ mem => by cases mem⟩
    | cons x xs =>
      refine ⟨rfl, ?_⟩
      intro ys mem
      cases List.eq_of_mem_singleton mem
      exact ⟨⟨List.cons_ne_nil _ _, count⟩, room⟩
  | case2 pending x xs more cut ih =>
    rw [leaves, ite_eq_left cut]
    have ne : pending ≠ [] := by
      intro empty
      subst pending
      exact Nat.lt_irrefl 1 cut.1
    let ⟨rows, valid⟩ := ih (by decide : 1 ≤ 65535)
      (fun many => False.elim (Nat.lt_irrefl 1 many))
    refine ⟨congrArg (fun ys => pending ++ ys) rows, ?_⟩
    intro ys mem
    cases mem with
    | head => exact ⟨⟨ne, count⟩, room⟩
    | tail _ h => exact valid _ h
  | case3 pending x xs more keep ih =>
    rw [leaves, ite_eq_right keep]
    let ⟨rows, valid⟩ := ih
      (Nat.le_of_not_lt (fun over =>
        keep ⟨Nat.lt_trans (by decide : 1 < 65535) over, .inr over⟩))
      (fun many => Nat.le_of_not_lt (fun over => keep ⟨many, .inl over⟩))
    exact ⟨rows.trans (List.append_assoc pending [x] xs), valid⟩

-- Only the last two leaves can change. Together they hold 2 to 131070
-- entries, so clamping the byte cut can leave both halves nonempty
-- with counts that fit in u16.
private theorem balanced (c : Config) (chunks : List (List Entry))
    (sized : ∀ ys, ys ∈ chunks → ys ≠ [] ∧ ys.length ≤ 65535) :
    (balance c chunks).flatten = chunks.flatten ∧
    ∀ ys, ys ∈ balance c chunks → ys ≠ [] ∧ ys.length ≤ 65535 := by
  induction chunks with
  | nil => exact ⟨rfl, sized⟩
  | cons a tail ih =>
    match tail with
    | [] => exact ⟨rfl, sized⟩
    | [b] =>
      rw [balance]
      cases Nat.lt_or_ge (leafSize c b) (Nat.div c.pageSize 3) with
      | inr notSparse =>
        rw [ite_eq_right (Nat.not_lt_of_ge notSparse)]
        exact ⟨rfl, sized⟩
      | inl sparse =>
        rw [ite_eq_left sparse]
        let ⟨aNe, aCount⟩ := sized a (.head _)
        let ⟨bNe, bCount⟩ := sized b (.tail _ (.head _))
        let xs := a ++ b
        have many : 1 < xs.length := by
          rw [List.length_append]
          exact Nat.add_le_add (List.length_pos_iff.mpr aNe)
            (List.length_pos_iff.mpr bNe)
        have room : xs.length ≤ 131070 := by
          rw [List.length_append]
          exact Nat.add_le_add aCount bCount
        let ⟨lo, hi⟩ := Tree.split_bounds xs many (Nat.div (payload xs) 2)
        let ⟨first, last, left, right⟩ := Tree.clamped room lo hi
        refine ⟨?_, ?_⟩
        · simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
            List.take_append_drop]
        intro ys mem
        cases List.mem_cons.mp mem with
        | inl e =>
          subst ys
          rw [← List.length_pos_iff, List.length_take,
            Nat.min_eq_left (Nat.le_of_lt last)]
          exact ⟨first, left⟩
        | inr e =>
          cases List.eq_of_mem_singleton e
          rw [← List.length_pos_iff, List.length_drop]
          exact ⟨Nat.sub_pos_of_lt last, right⟩
    | b :: d :: rest =>
      rw [balance]
      let ⟨rows, valid⟩ := ih (fun ys h => sized ys (.tail a h))
      refine ⟨congrArg (fun ys => a ++ ys) rows, ?_⟩
      intro ys mem
      cases mem with
      | head => exact sized a (.head _)
      | tail _ h => exact valid _ h

theorem law : Splice.LeafLaw := by
  intro c xs chunks plan
  let ⟨rows, valid⟩ :=
    greedy c [] xs (Nat.zero_le _) (fun many => by cases many)
  let ⟨same, sized⟩ := balanced c chunks (fun ys h => (valid ys h).1)
  refine ⟨?_, same.trans rows, sized⟩
  intro ys mem
  let ⟨⟨ne, _⟩, room⟩ := valid ys mem
  cases Nat.eq_or_lt_of_le (List.length_pos_iff.mpr ne) with
  | inl one => exact .inl one.symm
  | inr many => exact .inr (room many)

end SpliceLeaves
