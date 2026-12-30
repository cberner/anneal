-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BarrierRunClient
import HeaderFramesProof
import ReplayDeviceProof

namespace MVCC.BarrierRun
open ControllerPath MirEvidencePublishMir TypedCalls

variable {M : Type}

theorem consistent (h : Header M) (v : Version M) (a e b)
    (good : monitor a e = some b) :
    listen WriterMemory.relevant (WriterMemory.step v) (memory h v a) e =
      some (memory h v b) := by
  unfold monitor listen at good
  unfold listen
  cases audible : WriterMemory.relevant e with
  | false =>
    rw [audible] at good
    have eq : a = b := Option.some.inj good
    cases eq
    rfl
  | true =>
    rw [audible] at good
    change move a e = some b at good
    change WriterMemory.step v (memory h v a) e = some (memory h v b)
    unfold move at good
    cases step : advance a e with
    | none => rw [step] at good; cases good
    | some next =>
      obtain ⟨n, accepted⟩ := next
      rw [step] at good
      have eq : n = b := Option.some.inj good
      subst b
      cases accepted <;> rfl

theorem observed {io t} (used : Uses body_barrier [Slots.bit io] t)
    (h : Header M) (v : Version M) : Seen h v io t := by
  have evidence := Client.returned io
  cases actual : execute io with
  | none => rw [actual] at evidence; cases evidence
  | some pair =>
    rcases pair with ⟨vs, s⟩
    rw [actual, Option.map_some] at evidence
    obtain ⟨choices, reply, ext, order⟩ :
        decisions vs = [Slots.bit io] ∧ s.data.reply = some io ∧
        s.data.extended = !io ∧ s.data.ordered = !io := by
      simp only [Option.some.injEq, Prod.mk.injEq] at evidence
      exact evidence
    have cert := ReplayDevice.law _ _ _ Links.law.allPublishMir.link_barrier _ _
      (device io) State.phase monitor begin 25 vs s actual
    have checked := cert.checked t ⟨used.1, used.2.trans choices.symm⟩
    have frame := ReplayDevice.mapFrame (memory h v) (consistent h v) cert.frame
    obtain ⟨result, effect⟩ := ((HeaderFrames.law M h v).1 io).2 t used
    obtain ⟨_, header, released⟩ := checked.effect _ _ _ _ _ frame effect
    have back : Flow.reply t.events = s.data.reply := by
      rw [reply, result]
      cases io <;> rfl
    exact ⟨vs, s, checked, cert.raw, cert.unique, ⟨reply, back⟩, ⟨ext, order⟩, frame,
      header, released⟩

theorem law : Law := by
  intro io
  refine ⟨((HeaderFrames.law Unit (initial ()) ((initial ()).slots false)).1 io).1, ?_⟩
  intro t used M h v
  have yes := observed used h v
  refine ⟨yes, ?_⟩
  rintro ⟨_, _, other⟩
  obtain ⟨_, _, one⟩ := yes
  have equal := (one.reply.2.trans one.reply.1).symm.trans
    (other.reply.2.trans other.reply.1)
  cases io <;> cases equal

end MVCC.BarrierRun
