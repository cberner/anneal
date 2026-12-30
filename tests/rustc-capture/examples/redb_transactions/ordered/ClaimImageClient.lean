-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimImage

namespace MVCC.ClaimImage.Client
open Unpersisted

-- The two pages share one allocation id. Claiming the first one
-- leaves the id live. Claiming the second removes the last entry.
def pair : State :=
  ⟨fun p => p == 4 || p == 5, fun p => if p == 4 || p == 5 then some 7 else none,
    fun i => if i == 7 then [4, 5] else [], fun _ => false⟩

def next := ClaimFrames.after pair 4

theorem first (law : Law) :
    ∃ i : Sample, Started pair 4 i ∧ value i.keep = .scalar 0 ∧
      ¬Started next 4 i ∧ ¬Started pair 5 i := by
  obtain ⟨i, start⟩ := law.1 pair 4
  obtain ⟨⟨_, done⟩, fixed⟩ := law.2 _ _ _ i start
  refine ⟨i, start, done.same.2.2, ?_, ?_⟩
  · intro bad
    have eq : false = true := (fixed _ _ bad).2
    cases eq
  · intro bad
    cases (fixed _ _ bad).1

theorem last (law : Law) :
    ∃ i : Sample, Started next 5 i ∧
      (i.claim.view.read i.claim.input.after).tags.drops.reverse = [38] ∧
      (ClaimFrames.after next 5).byId 7 = [] := by
  obtain ⟨i, start⟩ := law.1 next 5
  obtain ⟨_, done⟩ := (law.2 _ _ _ i start).1
  exact ⟨i, start, done.claim.result.2.2, rfl⟩

end MVCC.ClaimImage.Client
