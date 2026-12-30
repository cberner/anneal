-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProcessFramesClient
import TypedStepsProof

namespace MVCC.ProcessFrames
open MirView State TypedCalls TypedSteps MirEvidenceUnpersistedMir

def Head (ds : List Nat) (seen : List Flow.Event) : State → Prop
  | .next pc e rest log =>
    pc = 9 ∧ rest = ds ∧ e 1 = .input 1 ∧ e 4 = .input 4 ∧
      e 14 = .result 6 ∧ e 20 = .result 7 ∧ ∀ tail, observe log tail = seen ++ tail
  | _ => False

theorem enter (ds) : Head ds head (blocks body_process 9 (entry 0 ds)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

variable {ds : List Nat} {seen : List Flow.Event} {s : State}

theorem turn (ok : Head (1 :: ds) seen s) :
    Head ds (seen ++ lap (.input 1) (.input 4) (.result 6) (.result 7))
      (blocks body_process 13 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, x, f, ids, it, past⟩ := ok
    refine ⟨rfl, rfl, x, f, ids, it, ?_⟩
    intro tail
    change observe log (lap (e 1) (e 4) (e 14) (e 20) ++ tail) = _
    rw [past, x, f, ids, it, List.append_assoc]
  | _ => cases ok

theorem endAt (ok : Head [0] seen s) :
    ∃ t : Call, blocks body_process 6 s = t.exit ∧ t.events = seen ++ turns [] := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, _, f, ids, it, past⟩ := ok
    refine ⟨⟨_, _⟩, rfl, ?_⟩
    change observe log (stop (e 4) (e 14) (e 20)) = _
    rw [past, f, ids, it]
    rfl
  | _ => cases ok

theorem loop (rs) (ok : Head (path rs) seen s) :
    ∃ t : Call, Steps body_process s t.exit ∧ t.events = seen ++ turns rs := by
  induction rs generalizing seen s with
  | nil =>
    obtain ⟨t, done, log⟩ := endAt ok
    have walk := count body_process s 6
    rw [done] at walk
    exact ⟨t, walk, log⟩
  | cons p ps ih =>
    obtain ⟨t, ran, log⟩ := ih (turn ok)
    refine ⟨t, (count _ s 13).trans ran, ?_⟩
    rw [log, List.append_assoc, turns]

end MVCC.ProcessFrames
