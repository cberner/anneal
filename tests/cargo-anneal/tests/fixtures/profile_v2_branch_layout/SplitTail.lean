-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitCall

namespace SplitCall
open Spec PageLog TreeFlow Dispatch BuilderBudget
open TreeFlow.Packing

variable {c : Config} {d : Directory} {s : Store}
  {xs tail : List Entry} {gs : Supply} {front : List (List Entry)}

private theorem extend (c : Config) (xs ys : List Entry)
    (over : Rebuild.divide c xs) : Rebuild.divide c (xs ++ ys) := by
  have sub : xs.Sublist (xs ++ ys) := List.sublist_append_left _ _
  have len := sub.length_le
  have offsets (w : Option Nat) :
      offsetBytes xs.length w.isSome ≤ offsetBytes (xs ++ ys).length w.isSome := by
    cases w
    · exact Nat.mul_le_mul_left _ len
    · exact Nat.le_refl _
  have bytes (f : Entry → Bytes) : (xs.map f).flatten.length ≤
      ((xs ++ ys).map f).flatten.length := by
    rw [List.map_append, List.flatten_append, List.length_append]
    exact Nat.le_add_right _ _
  refine ⟨Nat.lt_of_lt_of_le over.1 len, ?_⟩
  cases over.2 with
  | inr count => exact .inr (Nat.lt_of_lt_of_le count len)
  | inl size =>
    exact .inl (Nat.lt_of_lt_of_le size (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_left (offsets c.keyWidth) 4)
        (offsets c.valueWidth)) (Nat.add_le_add (bytes _) (bytes _))))

-- The sparse-tail path calls build_split without asking should_split.
-- The greedy scan already rejected the first row of the last chunk
-- when it tried to append that row to the preceding one.
private theorem boundary (c : Config) (pending rest : List Entry)
    (front : List (List Entry)) (a b : List Entry)
    (plan : Splice.leaves c pending rest = front ++ [a,b]) :
    Rebuild.divide c (a ++ b) := by
  induction pending, rest using Splice.leaves.induct c generalizing front with
  | case1 pending =>
    have size : 2 ≤ (Splice.leaves c pending []).length := by
      rw [plan, List.length_append]
      exact Nat.le_add_left _ _
    cases pending
    · exact False.elim (Nat.not_succ_le_zero _ size)
    · exact False.elim (Nat.lt_irrefl 1 size)
  | case2 pending x xs more cut ih =>
    rw [Splice.leaves, ite_eq_left cut] at plan
    cases front with
    | nil =>
      have pair := List.cons.inj plan
      have flat := (SpliceLeaves.greedy c [x] xs (by decide : 1 ≤ 65535)
        (fun many => False.elim (Nat.lt_irrefl 1 many))).1
      rw [pair.2, List.flatten_cons, List.flatten_nil, List.append_nil] at flat
      rw [← pair.1, flat, ← List.append_assoc]
      exact extend c more xs cut
    | cons _ front => exact ih front (List.cons.inj plan).2
  | case3 pending x xs more keep ih =>
    rw [Splice.leaves, ite_eq_right keep] at plan
    exact ih front plan

private theorem required {groups : List (List Entry)} {es : List Event}
    (decision : Tail c xs groups front tail es)
    (plan : groups = Splice.leaves c [] xs) (ne : tail ≠ []) :
    Rebuild.divide c tail := by
  cases decision with
  | short | keep => exact False.elim (ne rfl)
  | split front a b _ => exact boundary c [] xs front a b plan.symm

private theorem suffix (l : List Entry) (inputs : Inputs c xs)
    (rows : l ++ tail = xs) (ne : tail ≠ []) (limit : tail.length ≤ 131070) :
    Rebuild.Fit c tail := by
  subst xs
  have sub := List.sublist_append_right l tail
  obtain ⟨_, pairs, order, keys, values⟩ := inputs
  exact ⟨limit, ne, fun x mem => pairs x (sub.subset mem), order.sublist sub,
    fun k mem => keys k ((sub.map Prod.fst).subset mem),
    fun v mem => values v ((sub.map Prod.snd).subset mem)⟩

private theorem grantsAfter {k : Nat} {more : List (List Entry)}
    (funded : Grants c gs d k (front ++ more)) :
    Grants c gs (final d (writes gs k front)) (k + front.length) more := by
  induction front generalizing k d with
  | nil => exact funded
  | cons xs front ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih funded.2

-- Verify the store immediately before the two allocations and bind
-- the size calls to the same range passed by the replacement loop.
theorem tailSplit {es : List Event} (support : Supported c) (free : Disjoint d)
    (base : Present c s d) (inputs : Inputs c xs)
    (funded : Grants c gs d 0 (batches c xs))
    (decision : Tail c xs (Splice.leaves c [] xs) front tail es)
    (rows : front.flatten ++ tail = xs) (plan : batches c xs = front ++ divided tail)
    (ne : tail ≠ []) (limit : tail.length ≤ 131070) :
    let rs := writes gs 0 front
    Fill c xs tail front.flatten.length ∧
      Verified c d s rs ∧
      ∃ db, PageLog.execute c s rs = some db ∧
        Leaf c (final d rs) db tail (gs front.length) (gs (front.length + 1)) := by
  have split := required decision rfl ne
  have fit := suffix front.flatten inputs rows ne limit
  have fill := (Packing.greedy c xs inputs).2 front.flatten tail []
    (by rw [List.append_nil, rows])
  have allow := leafPlan c xs (batches c xs) support.1 inputs.2.1
    inputs.2.2.1 inputs.2.2.2.1 inputs.2.2.2.2 (.inr rfl)
  rw [plan] at funded allow
  have grants := grantsAfter funded
  have nonempty : tail.isEmpty = false := by
    cases tail with
    | nil => exact False.elim (ne rfl)
    | cons => rfl
  rw [Nat.zero_add, divided, nonempty] at grants
  have prior : Grants c gs d 0 front := by
    suffices ∀ (k : Nat) (e : Directory) (fs : List (List Entry)),
        Grants c gs e k (fs ++ divided tail) → Grants c gs e k fs from
      this _ _ front funded
    intro k e fs
    induction fs generalizing k e with
    | nil => exact fun _ => trivial
    | cons _ _ ih => exact fun h => ⟨h.1, ih _ _ h.2⟩
  have ok := TreeFlow.verified PageLog.law support free base
    (reserve prior (fun _ m => allow _ (List.mem_append.mpr (.inl m))))
  obtain ⟨db, done⟩ := SpliceRun.next ok
  exact ⟨fill.1, ok, db, done.2.1, leaf support done.2.2.2 done.2.2.1 fit
    split grants.1 grants.2.1⟩

end SplitCall
