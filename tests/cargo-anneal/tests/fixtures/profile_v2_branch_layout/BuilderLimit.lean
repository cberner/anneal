-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuilderBudgetSpec
import BuilderLimitSpec
import Init.Data.List.Lemmas

namespace BuilderLimit
open Spec BuilderBudget

-- The page stores two columns, but the input bound counts each pair once.
private theorem payload_le {xs : List Entry} (pairs : Pairs xs) :
    payload xs ≤ storedLimit * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e xs ih =>
    unfold payload
    rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons,
      List.length_append, List.length_append, Nat.add_assoc,
      Nat.add_left_comm _ e.2.length, ← Nat.add_assoc e.1.length e.2.length,
      List.length_cons, Nat.mul_succ, Nat.add_comm _ storedLimit]
    exact Nat.add_le_add (pairs e (.head _))
      (ih (fun x h => pairs x (.tail e h)))

private theorem keys_le {ks : List Bytes} (keys : Keys ks) :
    ks.flatten.length ≤ fieldLimit * ks.length := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ,
      Nat.add_comm _ fieldLimit]
    exact Nat.add_le_add (keys k (.head _))
      (ih (fun x h => keys x (.tail k h)))

private theorem offsets_le {n cap : Nat} (fixed : Bool) (count : n ≤ cap) :
    offsetBytes n fixed ≤ 4 * cap := by
  cases fixed with
  | false => exact Nat.mul_le_mul_left 4 count
  | true => exact Nat.zero_le _

-- Charge every possible offset slot, even when a fixed width omits a table.
-- The same bounds apply before splitting and at a count of one.
theorem leaf_le (c : Config) {xs : List Entry} {n : Nat}
    (pairs : Pairs xs) (count : xs.length ≤ n) :
    leafSize c xs ≤ 4 + 4 * n + 4 * n + storedLimit * n :=
  Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left (offsets_le _ count) 4)
      (offsets_le _ count))
    (Nat.le_trans (payload_le pairs) (Nat.mul_le_mul_left storedLimit count))

theorem branch_le (c : Config) {ks : List Bytes} {n : Nat}
    (keys : Keys ks) (count : ks.length ≤ n) :
    BranchBuild.size c.keyWidth ks ≤
      8 + 24 * (n + 1) + 4 * n + fieldLimit * n :=
  Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 24 (Nat.succ_le_succ count)) 8)
      (offsets_le _ count))
    (Nat.le_trans (keys_le keys) (Nat.mul_le_mul_left fieldLimit count))

theorem requests : BuilderBudget.Requests :=
  ⟨fun c _ pairs count =>
    Nat.lt_of_le_of_lt (leaf_le c pairs count) (by decide),
   fun c _ keys count =>
    Nat.lt_of_le_of_lt (branch_le c keys count) (by decide)⟩

theorem limits : BuilderBudget.Limits := by
  constructor
  · intro c xs page pairs packed
    have fits : leafSize c xs < 4294967296 := by
      cases packed with
      | inl one =>
        exact Nat.lt_of_le_of_lt (leaf_le c pairs (Nat.le_of_eq one))
          (by decide)
      | inr room => exact Nat.lt_of_le_of_lt room page
    have keyEnd : keyStart c xs.length + (xs.map Prod.fst).flatten.length ≤
        leafSize c xs := Nat.add_le_add_left (Nat.le_add_right _ _) _
    exact ⟨fun _ => Nat.lt_of_le_of_lt keyEnd fits, fun _ => fits⟩
  · intro c ks page keys packed _
    cases packed with
    | inl one =>
      exact Nat.lt_of_le_of_lt (branch_le c keys (Nat.le_of_eq one))
        (by decide)
    | inr room => exact Nat.lt_of_le_of_lt room page

end BuilderLimit
