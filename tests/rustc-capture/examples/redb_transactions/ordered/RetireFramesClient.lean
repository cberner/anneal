-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RetireFrames

namespace MVCC.RetireFrames.Client

theorem otherBranch {x p s} (before : Bound x p s) {y}
    (changed : (Shards.remove x p).1 ≠ (Shards.remove y p).1) :
    ¬Bound y p s := by
  intro after
  have eq := before.queue.2.symm.trans after.queue.2
  cases a : (Shards.remove x p).1 <;> cases b : (Shards.remove y p).1 <;>
    rw [a, b] at eq changed
  · exact changed rfl
  · cases eq
  · cases eq
  · exact changed rfl

theorem queued (law : Law) (p : Nat) (xs : List Nat) :
    ∃ s, Bound Shards.empty p s ∧ released s = some false ∧
      ReaderFrames.Completed s.queue (enqueue false p) xs (xs ++ [p]) := by
  obtain ⟨s, run⟩ := (law.2 Shards.empty p).1
  have seen := (law.2 _ _).2 _ run
  exact ⟨s, run, seen.decision, seen.deferred xs⟩

end MVCC.RetireFrames.Client
