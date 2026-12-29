-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReachDirectory
import Init.Data.List.TakeDrop

namespace Update.Reach
open Spec TreeFlow TreeEdit PageLog BuilderBudget
open TreeFlow.Repair

def Small (k : Bytes) := k.length ≤ fieldLimit

variable {ks xs : List Bytes} {k : Bytes}

theorem cons (head : Small k) (tail : Keys ks) : Keys (k :: ks) := by
  intro x mem
  cases mem with
  | head => exact head
  | tail _ h => exact tail _ h

theorem single (head : Small k) : Keys [k] :=
  cons head (fun _ h => by cases h)

theorem join (left : Keys ks) (right : Keys xs) : Keys (ks ++ xs) := by
  intro x mem
  exact (List.mem_append.mp mem).elim (left x) (right x)

theorem first (h : Keys ks) (i : Nat) : Keys (ks.take i) :=
  fun k mem => h k (List.mem_of_mem_take mem)

theorem rest (h : Keys ks) (i : Nat) : Keys (ks.drop i) :=
  fun k mem => h k (List.mem_of_mem_drop mem)

theorem selected (h : Keys ks) (i : Nat) : Small (ks[i]?.getD []) := by
  cases eq : ks[i]? with
  | none => exact Nat.zero_le _
  | some k => exact h k (List.mem_of_getElem? eq)

theorem range (p : Parent) (h : Keys p.a.ks) (i n : Nat) :
    Keys (interval p.key i n) := by
  induction n generalizing i with
  | zero => intro _ bad; cases bad
  | succ n ih => exact cons (selected h i) (ih _)

theorem newKeys {p : Parent} {z : Joined} (h : Keys p.a.ks) (extra : Keys z.keys) :
    Keys (p.rebuilt z).keys :=
  join (join (range p h _ _) extra) (range p h _ _)

theorem oneLeaf {xs : List Entry} :
    ∀ ps keys, some (Node.leaf xs) = some (.branch ps keys) → Keys keys := by
  intro _ _ bad
  cases bad

theorem noPage : ∀ ps keys, none = some (Node.branch ps keys) → Keys keys := by
  intro _ _ bad
  cases bad

theorem oneBranch {ps : List Page} (h : Keys ks) :
    ∀ qs keys, some (Node.branch ps ks) = some (.branch qs keys) → Keys keys := by
  intro _ _ eq
  cases eq
  exact h

end Update.Reach
