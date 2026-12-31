-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FilterLoopSpec
import Init.RCases
import Init.Data.List.Lemmas

namespace TableProgress.Filter
open Spec Point TableApi
open Dispatch (Data unit Regs put)

private theorem shorter {xs t} (h : Bound xs t) (x es) : Bound (x :: xs) (skipped es t) := by
  obtain ⟨n, rest⟩ := h
  refine ⟨Nat.succ_le_succ n, ?_⟩
  change (match t.result with
    | .found _ => t.remaining.length < (x :: xs).length ∧
        t.remaining.length + (t.tested + 1) = (x :: xs).length
    | .exhausted => t.remaining = [] ∧ t.tested + 1 = (x :: xs).length
    | .fault _ => t.remaining.length ≤ (x :: xs).length)
  cases eq : t.result <;> rw [eq] at rest
  · exact ⟨Nat.lt_succ_of_lt rest.1, congrArg Nat.succ rest.2⟩
  · exact Nat.le.step rest
  · exact ⟨rest.1, congrArg Nat.succ rest.2⟩

theorem bound (c w d n xs) : Bound xs (Trip c w d n xs) := by
  induction xs generalizing c n with
  | nil =>
    rw [Trip]
    cases w.readFault n
    · exact ⟨Nat.le.refl, rfl, rfl⟩
    · exact ⟨Nat.le.refl, Nat.le.refl⟩
  | cons x xs ih =>
    rw [Trip]
    cases w.readFault n with
    | some _ => exact ⟨Nat.zero_le _, Nat.le.refl⟩
    | none =>
      cases w.actionFault n with
      | some _ => exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.le.refl⟩
      | none =>
        cases w.accepts n x
        · exact shorter (ih _ (n + 1)) x _
        · exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.lt_succ_self _, rfl⟩

private theorem expose {s : Regs} {v} (h : s 1 = some v) :
    ∀ i, s i = put s 1 (some v) i := by
  intro i
  unfold put
  split
  · subst i; exact h
  rfl

private def Loop (w : Policy) (d : Scan.Side) (f : Finish)
    (s : Regs) (past : List Event) (t : Turn) :=
  Written (inner d) (t.result.reply w f) (t.finishAt.view f (t.result.phase f))
    ⟨[], List.reverseAux (t.events f) past⟩ 1 s ⟨(t.events f).map Event.result, past⟩

private theorem loop (c w d f n xs s past) (h : s 1 = some (Context.self c .running)) :
    Loop w d f s past (Trip c w d n xs) := by
  induction xs generalizing c n s past with
  | nil =>
    rw [Trip]
    cases w.readFault n with
    | some _ => cases d <;> exact .same (expose h) (.done 12 rfl rfl)
    | none =>
      obtain ⟨a, b, _, _, _⟩ := f
      cases d <;> cases a <;> cases b <;> exact .same (expose h) (.done 20 rfl rfl)
  | cons x xs ih =>
    rw [Trip]
    cases w.readFault n with
    | some _ => cases d <;> exact .same (expose h) (.done 12 rfl rfl)
    | none =>
      cases w.actionFault n with
      | some _ =>
        cases w.accepts n x <;> cases d <;> exact .same (expose h) (.done 25 rfl rfl)
      | none =>
        cases w.accepts n x with
        | true => cases d <;> exact .same (expose h) (.done 25 rfl rfl)
        | false =>
          let u := c.peek w n d
          let v := u.move w n d false
          let more := inspectRow c u w d false x ++ [act u v d false (ok (.word 1))]
          cases d <;> refine .same (expose h) (.more 15 rfl ?_) <;>
            exact ih v (n + 1) _ (List.reverseAux more past) rfl

theorem call : Call := by
  intro c w d f n xs t
  refine ⟨bound .., ?_⟩
  cases d <;> refine ⟨rfl, .more 1 rfl ?_⟩ <;> exact loop c w _ f n xs _ [] rfl

end TableProgress.Filter
