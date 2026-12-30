-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MarkFramesClient
import TypedStepsProof

namespace MVCC.MarkFrames
open MirView State TypedCalls TypedSteps MirEvidenceBuddyMir

def Head (ds : List Nat) (seen : List Flow.Event) : State → Prop
  | .next pc e rest log =>
    pc = 4 ∧ rest = ds ∧ e 1 = .input 1 ∧ e 3 = .input 3 ∧ e 9 = .result 2 ∧
      ∀ tail, observe log tail = seen ++ tail
  | _ => False

theorem enter (ds) : Head ds first (blocks body_mark 4 (entry 0 ds)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

variable {ds : List Nat} {seen : List Flow.Event} {s : State}

theorem turn (ok : Head (1 :: ds) seen s) :
    Head ds (seen ++ lap) (blocks body_mark 5 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, receiver, region, iterator, past⟩ := ok
    refine ⟨rfl, rfl, receiver, region, iterator, ?_⟩
    intro tail
    change observe log (ReclaimCode.next 4 (e 9) :: Flow.arm 4 1 ::
      Flow.Event.call 7 "core::ops::IndexMut::index_mut"
        [.field (e 1) 0, Flow.payload 4] ::
      Flow.Event.call 9 "tree_store::page_store::bitmap::BtreeBitmap::clear"
        [.result 7, e 3] :: tail) = _
    rw [past, receiver, iterator, region, List.append_assoc]
    rfl
  | _ => cases ok

theorem stopped (ok : Head [0] seen s) :
    ∃ t : Call, blocks body_mark 3 s = t.exit ∧ t.events = seen ++ turns 0 := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, _, _, iterator, past⟩ := ok
    refine ⟨⟨_, _⟩, rfl, ?_⟩
    change observe log [ReclaimCode.next 4 (e 9), Flow.arm 4 0, .returned Flow.unit] = _
    rw [iterator, past]
    rfl
  | _ => cases ok

theorem loop (n) (ok : Head (path n) seen s) :
    ∃ t : Call, Steps body_mark s t.exit ∧ t.events = seen ++ turns n := by
  induction n generalizing s seen with
  | zero =>
    obtain ⟨t, done, eq⟩ := stopped ok
    have steps := count body_mark s 3
    rw [done] at steps
    exact ⟨t, steps, eq⟩
  | succ n ih =>
    obtain ⟨t, steps, eq⟩ := ih (turn ok)
    rw [List.append_assoc] at eq
    exact ⟨t, (count _ s 5).trans steps, eq⟩

theorem available (n) :
    ∃ t, Uses body_mark (path n) t ∧ t.events = first ++ turns n := by
  obtain ⟨t, steps, eq⟩ := loop n (enter (path n))
  exact ⟨t, (TypedSteps.iffUses _ _ t).mp ((count _ _ 4).trans steps), eq⟩

end MVCC.MarkFrames
