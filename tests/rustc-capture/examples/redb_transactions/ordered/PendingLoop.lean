-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PendingScanClient
import TypedStepsProof

namespace MVCC.PendingScan
open MirView State TypedCalls TypedSteps MirEvidenceHorizonMir

-- The iterator and the guard have the same defining locals on every
-- lap. Other locals, including the candidate, can be overwritten.
def Head (ds : List Nat) (seen : List Flow.Event) : State → Prop
  | .next pc e rest log =>
    pc = 6 ∧ rest = ds ∧ e 2 = .result 1 ∧ e 11 = .result 4 ∧
      ∀ tail, observe log tail = seen ++ tail
  | _ => False

theorem enter (ds) : Head ds beginScan (blocks body_oldPending 6 (entry 0 ds)) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

variable {ds : List Nat} {seen : List Flow.Event} {s : State}

theorem miss (ok : Head (1 :: 0 :: ds) seen s) :
    Head ds (seen ++ again) (blocks body_oldPending 6 s) := by
  cases s with
  | next pc env rest log =>
    obtain ⟨rfl, rfl, guard, iterator, past⟩ := ok
    refine ⟨rfl, rfl, guard, iterator, ?_⟩
    intro tail
    change observe log ([ReclaimCode.next 6 (env 11), Flow.arm 6 1,
      Flow.deref 9 (env 2), HorizonCode.test, .branch (.result 11) 0] ++ tail) = _
    rw [iterator, guard, past, List.append_assoc]
    rfl
  | _ => cases ok

theorem hit (ok : Head [1, 1] seen s) :
    ∃ t : Call, blocks body_oldPending 8 s = t.exit ∧ t.events = seen ++ found := by
  cases s with
  | next pc env rest log =>
    obtain ⟨rfl, rfl, guard, iterator, past⟩ := ok
    refine ⟨⟨_, _⟩, rfl, ?_⟩
    change observe log [ReclaimCode.next 6 (env 11), Flow.arm 6 1, Flow.deref 9 (env 2),
      HorizonCode.test, .branch (.result 11) 1, .drop (env 2),
      .returned (Flow.just (Flow.payload 6))] = _
    rw [iterator, guard, past]
    rfl
  | _ => cases ok

theorem exhausted (ks) (ok : Head [0] seen s) :
    ∃ t : Call, blocks body_oldPending 5 s = t.exit ∧ t.events = seen ++ turns ks [] := by
  cases s with
  | next pc env rest log =>
    obtain ⟨rfl, rfl, guard, iterator, past⟩ := ok
    refine ⟨⟨_, _⟩, rfl, ?_⟩
    change observe log [ReclaimCode.next 6 (env 11), Flow.arm 6 0, .drop (env 2),
      .returned Flow.nothing] = _
    rw [iterator, guard, past]
    rfl
  | _ => cases ok

theorem loop (ks xs) (ok : Head (path ks xs) seen s) :
    ∃ t : Call, Steps body_oldPending s t.exit ∧ t.events = seen ++ turns ks xs := by
  induction xs generalizing seen s with
  | nil =>
    obtain ⟨t, done, log⟩ := exhausted ks ok
    have walk := count body_oldPending s 5
    rw [done] at walk
    exact ⟨t, walk, log⟩
  | cons i xs ih =>
    rw [path] at ok
    rw [turns]
    cases yes : ks.contains i with
    | true =>
      rw [ite_eq_left yes] at ok
      obtain ⟨t, done, log⟩ := hit ok
      have walk := count body_oldPending s 8
      rw [done] at walk
      exact ⟨t, walk, log⟩
    | false =>
      rw [yes] at ok
      obtain ⟨t, walk, log⟩ := ih (miss ok)
      rw [List.append_assoc] at log
      exact ⟨t, (count _ s 6).trans walk, log⟩

end MVCC.PendingScan
