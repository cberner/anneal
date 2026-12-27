-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySweepCopy
import EntrySweepEnd
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

variable {m : Merge} {es : List Event} {i : Nat} {b : Bool}
  {post : Data → Prop} {stop : Resume.Next}

-- Keep the peer borrow between the exact prefix and suffix of
-- the outer range loop. The suffix still has to return normally.
def Builds (b : Bool) (m : Merge) (calls : List Event) :=
  ∀ out es,
    visit b m (fun x => x = success out) (fun _ _ => False) (after m) es →
    visit b m (fun _ => False)
      (Resume.borrow (repair b)
        (Resume.returned (repair b) (calls ++ es) (success out))) (before m) []

private theorem outside (m : Merge) (n : Nat) (bound : i + n ≤ m.p.n)
    (away : i + n ≤ m.p.low ∨ m.p.high < i)
    (rest : loop b m post stop (i + n) es) :
    loop b m post stop i (span m.p i n ++ es) := by
  induction n generalizing i with
  | zero => exact rest
  | succ n ih =>
    have step : i + 1 + n = i + n.succ := Nat.add_right_comm _ _ _
    have next : i + 1 + n ≤ m.p.n := step.symm ▸ bound
    have le := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq step)
    have off (x : Nat) (lo : m.p.low ≤ x) (hi : x ≤ m.p.high) : i ≠ x := by
      cases away with
      | inl h => exact Nat.ne_of_lt (Nat.le_trans le (Nat.le_trans h lo))
      | inr h => exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hi h)
    rw [span, List.append_assoc]
    apply untouched (Nat.le_trans le bound) (off _ (Nat.min_le_left _ _)
        (Nat.le_max_left _ _)) (off _ (Nat.min_le_right _ _) (Nat.le_max_right _ _))
    refine ih next ?_ ?_
    · rw [step]
      exact away.imp_right Nat.lt_succ_of_lt
    rw [step]
    exact rest

theorem sweep (ok : m.p.Adjacent) {calls : List Event} (build : Builds b m calls)
    (out : Data) :
    loop b m (fun _ => False) (combine b m out calls) 0 (first m.p) := by
  have len : m.p.high + 1 + m.p.beyond = m.p.n := Nat.add_sub_of_le ok.both
  have tail := outside (i := m.p.high + 1) m m.p.beyond (Nat.le_of_eq len)
    (.inr (Nat.lt_succ_self _)) (post := fun x => x = success out)
    (b := b) (stop := fun _ _ => False) (es := release b m out)
      (by rw [len]; exact endLoop b m out)
  have pre := Nat.le_trans (Nat.min_le_left m.p.i m.p.neighbor)
    (Nat.le_of_lt ok.valid.2.1)
  unfold first
  apply outside m m.p.low (by rw [Nat.zero_add]; exact pre)
    (.inl (Nat.le_of_eq (Nat.zero_add _)))
  rw [Nat.zero_add]
  have ne : m.p.low ≠ m.p.high := Nat.ne_of_lt (Nat.le_of_eq ok.consecutive.symm)
  have different : m.p.neighbor ≠ m.p.i := by
    cases ok.order with
    | inl h => rw [h.1, h.2]; exact Ne.symm ne
    | inr h => rw [h.1, h.2]; exact ne
  have work (next : loop b m (fun x => x = success out) (fun _ _ => False)
      (m.p.neighbor + 1)
      (span m.p (m.p.high + 1) m.p.beyond ++ release b m out)) :
      loop b m (fun _ => False) (combine b m out calls) m.p.neighbor
        (readNode m.p m.p.neighbor) := by
    rw [← List.append_nil (readNode m.p m.p.neighbor)]
    exact beginVisit ok.peer different (build out _ (endVisit ok.peer next))
  cases ok.order with
  | inl h =>
    refine skip (Nat.lt_of_le_of_lt (Nat.le_of_eq h.1.symm) ok.valid.2.1) h.1.symm ?_
    rw [← ok.consecutive, ← h.2]
    apply work
    rw [h.2]
    exact tail
  | inr h =>
    rw [← h.2]
    apply work
    rw [h.2, ← ok.consecutive]
    exact skip ok.both h.1.symm tail

end Direct.Repair
