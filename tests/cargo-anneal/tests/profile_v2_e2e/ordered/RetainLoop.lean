-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RetainLoopSpec
import Init.RCases
import Init.Data.List.Lemmas

namespace TableProgress.Keep
open Spec Point TableApi
open Dispatch (Data unit Regs put)

private theorem budget (p : Plan) (n cur xs) :
    (Pass p n cur xs).tested ≤ (xs.takeWhile p.inside).length := by
  induction xs generalizing n cur with
  | nil => rw [Pass]; cases p.policy.readFault n <;> exact Nat.le.refl
  | cons x xs ih =>
    rw [Pass, List.takeWhile]
    cases p.policy.readFault n with
    | some _ => exact Nat.zero_le _
    | none =>
      cases p.inside x with
      | false => exact Nat.le.refl
      | true =>
        cases p.policy.actionFault n
        · exact Nat.succ_le_succ (ih (n + 1) _)
        · exact Nat.succ_le_succ (Nat.zero_le _)

private def frame (s : Regs) (p : Plan) (cur : Pending) :=
  put (put (put s 1 (some (p.atState cur))) 3 (some (input false p.hi))) 4 (some p.predicate)

private theorem expose {s : Regs} {p : Plan} {cur} (a : s 1 = some (p.atState cur))
    (b : s 3 = some (input false p.hi)) (c : s 4 = some p.predicate) :
    ∀ i, s i = frame s p cur i := by
  intro i
  unfold frame put
  split
  · subst i; exact c
  split
  · subst i; exact b
  split
  · subst i; exact a
  rfl

private def Loop (p : Plan) (s : Regs) (past : List Event) (r : Result) :=
  Written .retainScan (Filter.answer r.error) (p.atState r.post) ⟨[], List.reverseAux r.steps past⟩
    21 s ⟨r.steps.map Event.result, past⟩

private theorem loop (p n cur xs s past) (a : s 1 = some (Plan.atState p cur))
    (b : s 3 = some (input false p.hi)) (c : s 4 = some p.predicate) :
    Loop p s past (Pass p n cur xs) := by
  induction xs generalizing n cur s past with
  | nil => rw [Pass]; cases p.policy.readFault n <;> exact .same (expose a b c) (.done 15 rfl rfl)
  | cons x xs ih =>
    rw [Pass]
    cases p.policy.readFault n with
    | some _ => exact .same (expose a b c) (.done 15 rfl rfl)
    | none =>
      cases p.inside x with
      | false => exact .same (expose a b c) (.done 20 rfl rfl)
      | true =>
        cases p.policy.actionFault n with
        | some _ =>
          cases p.policy.accepts n x <;> exact .same (expose a b c) (.more 7 rfl (.done 18 rfl rfl))
        | none =>
          let u := p.motion.peek n cur
          cases p.policy.accepts n x <;>
            refine .same (expose a b c) (.more 7 rfl (.more 11 rfl ?_))
          · let v := p.motion.move n false u
            exact ih (n + 1) v _ (List.reverseAux (p.change cur u v x false (ok (.word 1))) past)
              rfl rfl rfl
          · let v := p.motion.move n true u
            exact ih (n + 1) v _ (List.reverseAux (p.change cur u v x true (ok (.word 1))) past)
              rfl rfl rfl

theorem scan : LoopLaw := by
  intro p lo rows pos fault
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · cases fault with
    | some e => cases lo <;> exact .done 10 rfl rfl
    | none =>
      cases lo <;> refine .more 7 rfl ?_ <;>
        exact loop p 0 (p.clean pos) (afterSeek p _ rows) _ [p.seek _ pos none] rfl rfl rfl
  · cases fault
    · exact budget p 0 (p.clean pos) (afterSeek p lo rows)
    · exact Nat.zero_le _

end TableProgress.Keep
