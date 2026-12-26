-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NeighborSpec
import Init.Data.List.Lemmas
import Neighbors

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {m : Merge} {out : Data} {es : List Event} {i : Nat}

theorem skip (more : i < m.p.n) (atPos : i = m.p.i)
    (rest : m.loop out (i + 1) es) : m.loop out i es := by
  cases m with
  | mk p data kind =>
    cases kind with
    | leaf page tag arg removed =>
      exact .more rfl more (.jump rfl (.yes rfl atPos (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231] (rest)))))
    | child x n =>
      exact .more rfl more (.jump rfl (.yes rfl atPos (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414] (rest)))))
    | group b n =>
      exact .more rfl more (.jump rfl (.yes rfl atPos (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602] (rest)))))

theorem untouched (more : i < m.p.n) (other : i ≠ m.p.i)
    (before : i ≠ m.p.neighbor) (rest : m.loop out (i + 1) es) :
    m.loop out i (m.p.unchanged i ++ es) := by
  have sub := Nat.not_lt_of_ge (Nat.lt_of_le_of_lt (Nat.zero_le _) more)
  unfold Parent.unchanged Parent.afterChild
  by_cases withKey : i < m.p.n - 1
  · rw [ite_eq_left withKey]
    cases m with
    | mk p data kind =>
      cases kind with
      | leaf page tag arg removed =>
        refine .more rfl more (.jump rfl (.no rfl other (.call rfl (.jump rfl (.call rfl
          (.jump rfl (.no rfl before (.call rfl (.call rfl
          (.check rfl sub (.yes rfl withKey
          (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231, 238] ?_))))))))))))
        change Run _ _ 175 (Dispatch.pack
          ((Merge.mk p data (.leaf page tag arg removed)).state (i + 1) ++
            [(238, .word i)])) _
        exact .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
          (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231] (rest)))))))
      | child x n =>
        refine .more rfl more (.jump rfl (.no rfl other (.call rfl (.jump rfl (.call rfl
          (.jump rfl (.no rfl before (.call rfl (.call rfl
          (.check rfl sub (.yes rfl withKey
          (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414, 421] ?_))))))))))))
        change Run _ _ 272 (Dispatch.pack
          ((Merge.mk p data (.child x n)).state (i + 1) ++
            [(421, .word i)])) _
        exact .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
          (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414] (rest)))))))
      | group b n =>
        refine .more rfl more (.jump rfl (.no rfl other (.call rfl (.jump rfl (.call rfl
          (.jump rfl (.no rfl before (.call rfl (.call rfl
          (.check rfl sub (.yes rfl withKey
          (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602, 609] ?_))))))))))))
        change Run _ _ 400 (Dispatch.pack
          ((Merge.mk p data (.group b n)).state (i + 1) ++
            [(609, .word i)])) _
        exact .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
          (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602] (rest)))))))
  rw [ite_eq_right withKey]
  cases m with
  | mk p data kind =>
    cases kind with
    | leaf page tag arg removed =>
      exact .more rfl more (.jump rfl (.no rfl other (.call rfl (.jump rfl (.call rfl
        (.jump rfl (.no rfl before (.call rfl (.call rfl (.check rfl sub
        (.no rfl withKey (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231] (rest))))))))))))))))
    | child x n =>
      exact .more rfl more (.jump rfl (.no rfl other (.call rfl (.jump rfl (.call rfl
        (.jump rfl (.no rfl before (.call rfl (.call rfl (.check rfl sub
        (.no rfl withKey (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414] (rest))))))))))))))))
    | group b n =>
      exact .more rfl more (.jump rfl (.no rfl other (.call rfl (.jump rfl (.call rfl
        (.jump rfl (.no rfl before (.call rfl (.call rfl (.check rfl sub
        (.no rfl withKey (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602] (rest))))))))))))))))

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {m : Merge} {out : Data} {es : List Event} {i : Nat}

theorem beginVisit (more : m.p.neighbor < m.p.n)
    (peer : m.p.neighbor ≠ m.p.i) (rest : m.visit out m.beginAt es) :
    m.loop out m.p.neighbor (m.p.readNode m.p.neighbor ++ es) := by
  cases m with
  | mk p data kind =>
    cases kind with
    | leaf page tag arg removed =>
      exact .more rfl more (.jump rfl (.no rfl peer (.call rfl (.jump rfl (.call rfl
        (.jump rfl (.yes rfl rfl
        (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231] (rest)))))))))
    | child x n =>
      exact .more rfl more (.jump rfl (.no rfl peer (.call rfl (.jump rfl (.call rfl
        (.jump rfl (.yes rfl rfl
        (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414] (rest)))))))))
    | group b n =>
      exact .more rfl more (.jump rfl (.no rfl peer (.call rfl (.jump rfl (.call rfl
        (.jump rfl (.yes rfl rfl
        (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602] (rest)))))))))

theorem endVisit (more : m.p.neighbor < m.p.n)
    (rest : m.loop out (m.p.neighbor + 1) es) :
    m.visit out m.endAt (m.p.afterChild m.p.high ++ es) := by
  have sub := Nat.not_lt_of_ge (Nat.lt_of_le_of_lt (Nat.zero_le _) more)
  unfold Parent.afterChild
  by_cases last : m.p.high < m.p.n - 1
  · rw [ite_eq_left last]
    cases m with
    | mk p data kind =>
      cases kind with
      | leaf page tag arg removed =>
        exact .jump rfl (.call rfl (.check rfl sub (.yes rfl last (.call rfl (.jump rfl
          (.call rfl (.jump rfl (.jump rfl (.jump rfl
          (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231] (rest)))))))))))
      | child x n =>
        exact .jump rfl (.call rfl (.check rfl sub (.yes rfl last (.call rfl (.jump rfl
          (.call rfl (.jump rfl (.jump rfl (.jump rfl
          (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414] (rest)))))))))))
      | group b n =>
        exact .jump rfl (.call rfl (.check rfl sub (.yes rfl last (.call rfl (.jump rfl
          (.call rfl (.jump rfl (.jump rfl (.jump rfl
          (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602] (rest)))))))))))
  rw [ite_eq_right last]
  cases m with
  | mk p data kind =>
    cases kind with
    | leaf page tag arg removed =>
      exact .jump rfl (.call rfl (.check rfl sub (.no rfl last (.jump rfl (.jump rfl
        (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231] (rest))))))))
    | child x n =>
      exact .jump rfl (.call rfl (.check rfl sub (.no rfl last (.jump rfl (.jump rfl
        (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 378, 379, 380, 385, 399, 414] (rest))))))))
    | group b n =>
      exact .jump rfl (.call rfl (.check rfl sub (.no rfl last (.jump rfl (.jump rfl
        (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 566, 567, 568, 573, 587, 602] (rest))))))))

theorem endLoop (m : Merge) (out : Data) :
    m.loop out m.p.n (m.release out) := by
  have stop := Nat.le_refl m.p.n
  cases m with
  | mk p data kind =>
    cases kind with
    | leaf page tag arg removed =>
      exact .stop rfl stop (.jump rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
        (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
        (.call rfl (.jump rfl (.done rfl rfl))))))))))))))
    | child x n =>
      exact .stop rfl stop (.jump rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
        (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
        (.call rfl (.jump rfl (.done rfl rfl))))))))))))))
    | group b n =>
      exact .stop rfl stop (.jump rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
        (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
        (.call rfl (.jump rfl (.done rfl rfl))))))))))))))

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {m : Merge} {out : Data} {es : List Event} {i : Nat}

private theorem span (m : Merge) (n : Nat) (bound : i + n ≤ m.p.n)
    (away : i + n ≤ m.p.low ∨ m.p.high < i)
    (rest : m.loop out (i + n) es) :
    m.loop out i (m.p.span i n ++ es) := by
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
    rw [Parent.span, List.append_assoc]
    apply untouched (Nat.le_trans le bound) (off _ (Nat.min_le_left _ _)
        (Nat.le_max_left _ _)) (off _ (Nat.min_le_right _ _) (Nat.le_max_right _ _))
    refine ih next ?_ ?_
    · rw [step]
      exact away.imp_right Nat.lt_succ_of_lt
    rw [step]
    exact rest

private theorem meeting (ok : m.p.Adjacent) (calls : List Event)
    (combine : m.builds calls) (rest : m.loop out (m.p.high + 1) es) :
    m.loop out m.p.low (m.around calls ++ es) := by
  have ne : m.p.low ≠ m.p.high := Nat.ne_of_lt (Nat.le_of_eq ok.consecutive.symm)
  have different : m.p.neighbor ≠ m.p.i := by
    cases ok.order with
    | inl h => rw [h.1, h.2]; exact Ne.symm ne
    | inr h => rw [h.1, h.2]; exact ne
  have work (next : m.loop out (m.p.neighbor + 1) es) :
      m.loop out m.p.neighbor (m.around calls ++ es) := by
    unfold Merge.around
    rw [List.append_assoc, List.append_assoc]
    exact beginVisit ok.peer different (combine _ _ (endVisit ok.peer next))
  cases ok.order with
  | inl h =>
    refine skip (Nat.lt_of_le_of_lt (Nat.le_of_eq h.1.symm) ok.valid.2.1) h.1.symm ?_
    rw [← ok.consecutive, ← h.2]
    apply work
    rw [h.2]
    exact rest
  | inr h =>
    rw [← h.2]
    apply work
    rw [h.2, ← ok.consecutive]
    exact skip ok.both h.1.symm rest

theorem sweep (ok : m.p.Adjacent) (calls : List Event) (combine : m.builds calls)
    (out : Data) : m.loop out 0 (m.sweep calls out) := by
  have len : m.p.high + 1 + m.p.beyond = m.p.n := Nat.add_sub_of_le ok.both
  have after := span (i := m.p.high + 1) m m.p.beyond (Nat.le_of_eq len)
    (.inr (Nat.lt_succ_self _)) (out := out) (es := m.release out)
      (by rw [len]; exact endLoop m out)
  have pre := Nat.le_trans (Nat.min_le_left m.p.i m.p.neighbor)
    (Nat.le_of_lt ok.valid.2.1)
  unfold Merge.sweep
  apply span m m.p.low (by rw [Nat.zero_add]; exact pre)
    (.inl (Nat.le_of_eq (Nat.zero_add _)))
  rw [Nat.zero_add]
  exact meeting ok calls combine after

end TreeFlow.Repair
