-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveRetire

namespace MVCC.MoveRetire.Client
open PageTracking

-- The ordinary untrack operation succeeds, but this transfer through
-- the independent Ignore tracker would leave a stale data entry.
theorem tracked (law : Law) (x : MemoryOps.State) (p : Nat)
    (one : x.user = .track [p]) :
    update true false p x.user = some (.track []) ∧ ∀ b xs t, ¬Recycled x p b xs t := by
  constructor
  · rw [one]
    simp [update]
  · intro b xs t attempt
    have missing := (((law _ _).2.2 b xs t).mp attempt).1
    rw [one] at missing
    exact missing (.head _)

theorem independent (law : Law) (x : MemoryOps.State) (p : Nat)
    (other : p ∉ entries x.user) {b xs} (released : MergeFrames.Release x.bitmap p b xs) :
    Recycled x p b xs x.user :=
  ((law x p).2.2 _ _ _).mpr ⟨other, rfl, released⟩

end MVCC.MoveRetire.Client
