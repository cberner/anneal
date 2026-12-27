-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Publication
import SlotProof

namespace MVCC.Publication
open Flow

theorem slots : SlotWrites := ⟨rfl, rfl⟩
theorem footprint : Footprint := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem barrier : Pending := ⟨rfl, rfl⟩

theorem immediate : Immediate := by
  refine ⟨rfl, ?_⟩
  intro shrink two shrunk h
  cases shrink with
  | none =>
    cases shrunk with
    | false => cases two <;> exact ⟨rfl, rfl⟩
    | true => cases h rfl
  | some force =>
    cases force <;> cases two <;> cases shrunk <;> exact ⟨rfl, rfl⟩

theorem resizeError (two : Bool) :
    trace PublishMir.publish (failurePath two .resize) =
      some ((ready (some false) two true).dropLast ++
        [arm 102 1, errorExit 105 102, .branch (.lit 0) 0, .returned (.result 105)]) := by
  cases two <;> rfl

theorem errors : Errors := by
  intro e two
  have path : failedEvents e two = some (rejected two e) := by
    cases e with
    | resize =>
      rw [failedEvents, resizeError]
      cases two <;> rfl
    | _ => cases two <;> rfl
  refine ⟨path, ?_⟩
  rw [path]
  cases e <;> cases two <;> rfl

theorem effects : Effects := by
  intro Map h v
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [barrier.1]
    rfl
  · rw [barrier.2]
    rfl
  · intro e two
    rw [(errors e two).1]
    cases e <;> cases two <;> rfl
  · intro policy two shrunk valid
    rw [(immediate.2 policy two shrunk valid).2]
    rfl

theorem visible : Visibility := by
  intro Map h v m
  dsimp only
  rw [load_latest]
  cases h with
  | mk slots primary pending =>
    cases primary <;> cases m <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law :=
  ⟨slots, footprint, barrier, immediate, errors, effects, visible⟩

end MVCC.Publication
