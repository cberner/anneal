-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestLoopSteps
import ReaderFramesProof

namespace MVCC.LowestLoop
open MirView TypedCalls TypedSteps MirEvidenceBuddyMir

variable {s : State} {seen : List Flow.Event} {c : Cursor}

theorem splitting (n) (ok : Head 25 (down n) c seen s) :
    ∃ t : Call, Steps body_findLow s t.exit ∧
      t.events = seen ++ halves c.index c.block n := by
  induction n generalizing s seen c with
  | zero =>
    obtain ⟨t, eq, log⟩ := returned ok
    have walk := count body_findLow s 4
    rw [eq] at walk
    exact ⟨t, walk, log⟩
  | succ n ih =>
    obtain ⟨t, steps, log⟩ := ih (splitOff ok)
    rw [List.append_assoc] at log
    exact ⟨t, (count _ s 13).trans steps, log⟩

theorem comparing (ms n) (ok : Head 10 (scan ms n) c seen s) :
    ∃ t : Call, Steps body_findLow s t.exit ∧ t.events = seen ++ turns c ms n := by
  induction ms generalizing s seen c with
  | nil =>
    obtain ⟨t, steps, log⟩ := splitting n (endScan ok)
    rw [List.append_assoc] at log
    exact ⟨t, (count _ s 3).trans steps, log⟩
  | cons m ms ih =>
    obtain ⟨t, steps, log⟩ := ih (nextTurn m ok)
    rw [List.append_assoc] at log
    exact ⟨t, (count _ s (length m)).trans steps, log⟩

theorem available (ms n) : ∃ t, Bound ms n t ∧ t.events = calls ms n := by
  obtain ⟨t, walk, log⟩ := comparing ms n (began _)
  exact ⟨t, (TypedSteps.iffUses _ _ t).mp ((count _ _ 7).trans walk), log⟩

theorem law : Law := by
  intro ms n
  obtain ⟨t, ok, log⟩ := available ms n
  refine ⟨⟨t, ok⟩, ?_⟩
  intro u bound
  have eq : t = u := (TypedSteps.law body_findLow).2 _ |>.2 _ _ ok bound
  subst u
  refine ⟨log, ?_⟩
  intro S act x y result
  apply ReaderFrames.completed
  rw [log]
  exact result

end MVCC.LowestLoop
