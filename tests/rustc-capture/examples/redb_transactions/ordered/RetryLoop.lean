-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RetryFramesClient
import TypedStepsProof

namespace MVCC.RetryFrames
open MirView State TypedCalls TypedSteps MirEvidenceBuddyMir

def Head (ds : List Nat) (seen : List Flow.Event) : State → Prop
  | .next pc e rest log =>
    pc = 1 ∧ rest = ds ∧ e 1 = .input 1 ∧ e 2 = .input 2 ∧ e 3 = .input 3 ∧
      ∀ tail, observe log tail = seen ++ tail
  | _ => False

theorem enter (ds) : Head ds [] (blocks body_retry 1 (entry 0 ds)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

def start (e : Flow.Env) := [BuddyCode.tracker 1 (e 1),
  Flow.Event.call 2 BuddyMir.find.path [.result 1, e 2]]

def selected (e : Flow.Env) (low : Bool) :=
  start e ++ [Flow.arm 2 1, BuddyCode.region 4 (e 1) (Flow.payload 2),
    .branch (e 3) (Slots.bit low), .call (if low then 7 else 9)
      (if low then BuddyMir.findLow.path else BuddyMir.alloc.path) [.result 4, e 2]]

variable {ds : List Nat} {seen : List Flow.Event} {s : State}

theorem fixed {e : Flow.Env} (policy : e 3 = .input 3) :
    e = Flow.put e 3 (.input 3) := by
  funext i
  unfold Flow.put
  cases yes : i == 3 with
  | false => rfl
  | true =>
    have same := beq_iff_eq.mp yes
    subst i
    exact policy

theorem turn (low : Bool) (ok : Head (1 :: Slots.bit low :: 0 :: ds) seen s) :
    Head ds (seen ++ reject low) (blocks body_retry 11 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, state, order, policy, past⟩ := ok
    have eq (tail : List Flow.Event) : observe log (selected e low ++
        [Flow.arm (if low then 7 else 9) 0, BuddyCode.tracker 14 (e 1),
         .call 15 "tree_store::page_store::region::RegionTracker::mark_full"
           [.result 14, e 2, Flow.payload 2]] ++ tail) =
        seen ++ reject low ++ tail := by
      rw [past, selected, start, state, order, policy, List.append_assoc seen]
      cases low <;> rfl
    rw [fixed policy] at eq ⊢
    cases low <;> exact ⟨rfl, rfl, state, order, rfl, eq⟩
  | _ => cases ok

theorem hit (low : Bool) (ok : Head [1, Slots.bit low, 1] seen s) :
    ∃ t : Call, blocks body_retry 11 s = t.exit ∧ t.events = seen ++ selectPage low := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, state, order, policy, past⟩ := ok
    have eq : observe log (selected e low ++
        [Flow.arm (if low then 7 else 9) 1,
         .call 12 BuddyMir.number.path [Flow.payload 2,
           Flow.payload (if low then 7 else 9), e 2], Flow.ok (Flow.just (.result 12))]) =
        seen ++ selectPage low := by
      rw [past, selected, start, state, order, policy]
      cases low <;> rfl
    rw [fixed policy] at eq ⊢
    cases low <;> exact ⟨⟨_, _⟩, rfl, eq⟩
  | _ => cases ok

theorem stopped (ok : Head [0] seen s) :
    ∃ t : Call, blocks body_retry 5 s = t.exit ∧ t.events = seen ++ exhausted := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, state, order, _, past⟩ := ok
    refine ⟨⟨_, _⟩, rfl, ?_⟩
    change observe log (start e ++ [Flow.arm 2 0, Flow.ok Flow.nothing]) = _
    rw [past, start, state, order]
    rfl
  | _ => cases ok

theorem loop (low ok misses) (head : Head (path low ok misses) seen s) :
    ∃ t : Call, Steps body_retry s t.exit ∧ t.events = seen ++ calls low ok misses := by
  induction misses generalizing s seen with
  | nil =>
    cases ok with
    | false =>
      obtain ⟨t, eq, log⟩ := stopped head
      have walk := count body_retry s 5
      rw [eq] at walk
      exact ⟨t, walk, log⟩
    | true =>
      obtain ⟨t, eq, log⟩ := hit low head
      have walk := count body_retry s 11
      rw [eq] at walk
      exact ⟨t, walk, log⟩
  | cons _ rest ih =>
    obtain ⟨t, ran, log⟩ := ih (turn low head)
    rw [List.append_assoc] at log
    exact ⟨t, (count _ s 11).trans ran, log⟩

end MVCC.RetryFrames
