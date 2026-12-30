-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrackingFrames

namespace MVCC.TrackingFrames.Client

-- A system allocation leaves the closed user tracker untouched.
-- Reusing that same call as a user allocation is impossible.
theorem closed (law : Law) (p : Nat) :
    ∃ s, Bound .ignore true s ∧ returned false p .closed s = some .closed ∧
      ¬Bound .closed true s := by
  obtain ⟨s, used, same⟩ := ((law false true p .closed).2.2 _).mp rfl
  exact ⟨s, used, same, fun bad => (law true true p .closed).1.mp ⟨s, bad⟩ rfl⟩

-- A successful return from the caller is not enough when the
-- tracker already contains that page.
theorem twice (law : Law) {s} (used : Bound (.track [7]) true s) :
    returned true 7 (.track [7]) s = none :=
  ((law true true 7 (.track [7])).2.1 _ used).exact

end MVCC.TrackingFrames.Client
