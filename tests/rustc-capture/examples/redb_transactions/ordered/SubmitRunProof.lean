-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SubmitRunClient
import SubmitCallsProof
import TagRunProof

namespace MVCC.SubmitRun
open TagRun (proved)
open SubmitCalls (Route Bound Stack)

theorem entered (failed) :
    (outer failed).Proven ∧ (checked failed).Proven ∧
    (latched failed).Proven ∧ (release failed).Proven := by
  have links := Links.law.allFinishMir
  obtain ⟨a, b, c, d⟩ := Client.entered failed
  exact ⟨proved (c := outer failed) links.link_commit a,
    proved (c := checked failed) links.link_checkedCommit b,
    proved (c := latched failed) links.link_latched c,
    proved (c := release failed) links.link_latchDrop d⟩

theorem actions : armed.Proven ∧ invalidate.Proven ∧ disarm.Proven := by
  have links := Links.law.allFinishMir
  obtain ⟨a, b, c⟩ := Client.latchActions
  exact ⟨proved (c := armed) links.link_armLatch a,
    proved (c := invalidate) links.link_invalidate c,
    proved (c := disarm) links.link_disarmLatch b⟩

theorem final (failed : Bool) (t) : TypedCalls.Uses (SubmitCalls.action failed) [] t ↔
    (onDrop failed).Seen t := by
  cases failed
  · exact actions.2.2.2.1 t
  · exact actions.2.1.2.1 t

theorem dispatch (q t r) : (helper q t r).Proven :=
  proved (c := helper q t r) Links.law.allCommitMir.link_helper (Client.dispatch q t r)

variable {q t : Bool} {r : Replies} {s : Stack}

theorem bound : Bound q t r.route s ↔ Completed q t r s := by
  obtain ⟨a, b, c, d⟩ := entered r.route.failed
  have run := (dispatch q t r).2.1 s.helper
  have arm := actions.1.2.1 s.arm
  have after := final r.route.failed s.action
  constructor
  · intro h
    exact ⟨run.mp h.dispatch, (c.2.1 _).mp h.latched, arm.mp h.armed, (d.2.1 _).mp h.dropped,
      after.mp h.final, (b.2.1 _).mp h.entered, (a.2.1 _).mp h.called⟩
  · intro h
    exact ⟨run.mpr h.dispatch, (c.2.1 _).mpr h.latch, arm.mpr h.arm, (d.2.1 _).mpr h.release,
      after.mpr h.action, (b.2.1 _).mpr h.enter, (a.2.1 _).mpr h.call⟩

def sample : Route → Replies
  | .directory => ⟨.deferred, true, false, false⟩
  | .record => ⟨.immediate, false, true, false⟩
  | .worker mode b => ⟨mode, false, false, b⟩

theorem injective {a b : Bool} (h : Slots.bit a = Slots.bit b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem stage {a b : Route} {k m : Bool} {z : Stack}
    (x : Bound q t a s) (y : Bound k m b z) (same : s.helper = z.helper) :
    q = k ∧ t = m ∧ a = b := by
  have trace := x.dispatch.2.symm.trans ((congrArg TypedCalls.Call.path same).trans y.dispatch.2)
  have head := List.cons.inj trace
  have restore := (List.cons.inj (List.cons.inj head.2).2).1
  refine ⟨injective head.1, injective restore, ?_⟩
  have selected : SubmitCalls.selected s = SubmitCalls.selected z := by
    unfold SubmitCalls.selected
    rw [same]
  have observed := (SubmitCalls.seen x).reply
  rw [selected] at observed
  have result := Option.some.inj (observed.symm.trans (SubmitCalls.seen y).reply)
  have target := Prod.mk.inj result
  have error := (Prod.mk.inj target.2).1
  have mode := target.1
  have length := congrArg List.length trace
  cases a <;> cases b <;> solve
    | rfl
    | cases mode
    | cases length
    | cases mode; cases error; rfl

theorem selected {a} : Bound q t a s ↔ Selected q t a s := by
  constructor
  · intro used
    have same : (sample a).route = a := by
      cases a with
      | worker mode _ => cases mode <;> rfl
      | _ => rfl
    have all : ∀ r : Replies, r.route = a → Completed q t r s := by
      intro replies eq
      apply bound.mp
      rw [eq]
      exact used
    exact ⟨⟨_, same, all _ same⟩, all, fun _ _ _ h => stage (bound.mpr h) used rfl⟩
  · rintro ⟨⟨_, rfl, seen⟩, _⟩
    exact bound.mpr seen

theorem law : Law := by
  refine ⟨actions.1, actions.2.1, actions.2.2, entered, ?_, fun _ _ _ _ => selected⟩
  intro quick restore replies
  obtain ⟨stack, used⟩ := SubmitCalls.available quick restore replies.route
  exact ⟨dispatch _ _ _, ⟨stack, bound.mp used⟩, fun _ => bound⟩

end MVCC.SubmitRun
