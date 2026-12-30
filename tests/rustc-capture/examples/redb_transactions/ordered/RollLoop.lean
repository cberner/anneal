-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RollFramesClient
import TypedStepsProof

namespace MVCC.RollFrames
open MirView State TypedCalls TypedSteps MirEvidenceFinishMir

def Head (ds : List Nat) (seen : List Flow.Event) : State → Prop
  | .next pc e rest log =>
    pc = 5 ∧ rest = ds ∧ e 1 = .input 1 ∧ e 6 = .result 2 ∧ e 10 = .result 3 ∧
      ∀ tail, observe log tail = seen ++ tail
  | _ => False

theorem enter (ds) : Head ds FinishCode.beginDrain (blocks body_rollPages 5 (entry 0 ds)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

variable {ds : List Nat} {seen : List Flow.Event} {s : State}

theorem turn (ok : Head (1 :: ds) seen s) :
    Head ds (seen ++ step) (blocks body_rollPages 7 s) := by
  cases s with
  | next pc env rest log =>
    · obtain ⟨rfl, rfl, receiver, taken, iterator, past⟩ := ok
      refine ⟨rfl, rfl, receiver, taken, iterator, ?_⟩
      intro tail
      change observe log ([Flow.Event.call 5 "core::iter::Iterator::next" [env 10],
        Flow.arm 5 1, Flow.deref 8 (.field (env 1) 0),
        .call 10 "tree_store::page_store::base::PageTracker::ignore" [],
        free, .drop (.result 10)] ++ tail) = _
      rw [iterator, receiver, past, List.append_assoc]
      rfl
  | _ => cases ok

theorem endAt (ok : Head [0] seen s) :
    ∃ t : Call, blocks body_rollPages 4 s = t.exit ∧ t.events = seen ++ turns [] := by
  cases s with
  | next pc env rest log =>
    · obtain ⟨rfl, rfl, _, taken, iterator, past⟩ := ok
      refine ⟨⟨_, _⟩, rfl, ?_⟩
      change observe log [Flow.Event.call 5 "core::iter::Iterator::next" [env 10],
        Flow.arm 5 0, .drop (env 6), .returned Flow.unit] = _
      rw [iterator, taken, past]
      rfl
  | _ => cases ok

theorem loop (pages) (ok : Head (path pages) seen s) :
    ∃ t : Call, Steps body_rollPages s t.exit ∧ t.events = seen ++ turns pages := by
  induction pages generalizing seen s with
  | nil =>
    obtain ⟨t, done, log⟩ := endAt ok
    have walk := count body_rollPages s 4
    rw [done] at walk
    exact ⟨t, walk, log⟩
  | cons p ps ih =>
    obtain ⟨t, ran, log⟩ := ih (turn ok)
    refine ⟨t, (count _ s 7).trans ran, ?_⟩
    rw [log, List.append_assoc, turns]

end MVCC.RollFrames
