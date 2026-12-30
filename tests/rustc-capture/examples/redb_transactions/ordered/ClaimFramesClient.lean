-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimFrames
import CallbackClient

namespace MVCC.ClaimFrames.Client
def pool := Callbacks.Client.initial

-- Returning a page removes both indexes. Removing the other page in
-- the epoch takes the last-item arm. A repeated claim must then miss.
theorem last (law : Law) :
    let x := after pool 3
    let y := after x 8
    (∃ a, Filter x 8 a ∧ a.nested.take.path = [1, 1, 0, 1] ∧
      ReaderFrames.Completed a.nested.attempt (release 8) [] [8]) ∧
    (∃ b, Filter y 8 b ∧ b.nested.take.path = [0] ∧ b.nested.release = none) := by
  intro x y
  obtain ⟨⟨a, hit⟩, checked⟩ := (law.2 x 8).2
  obtain ⟨⟨b, miss⟩, _⟩ := (law.2 y 8).2
  refine ⟨⟨a, hit, hit.nested.owned.2, (checked a hit).nested.freed⟩,
    b, miss, miss.nested.owned.2, ?_⟩
  have helper := miss.nested.helper
  cases eq : b.nested.release with
  | none => rfl
  | some t => rw [eq] at helper; cases helper

theorem repeated {a} (hit : Filter pool 3 a) : ¬Filter (after pool 3) 3 a := by
  intro again
  have mismatch : [1, 1, 0, 0] = [0] :=
    hit.nested.owned.2.symm.trans again.nested.owned.2
  cases mismatch

end MVCC.ClaimFrames.Client
