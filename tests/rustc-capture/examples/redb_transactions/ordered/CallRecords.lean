-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedCallsProof
import NativeWitness

namespace MVCC.TypedCalls

def Runs (b : MirView.Body) (ds : List Nat) :=
  (∃ t, Uses b ds t) ∧ ∀ t, Uses b ds t → MirView.trace b ds = some t.events

theorem records {b name p ds} (link : MirView.Matches b name p)
    (ok : (Flow.trace p ds).isSome = true) : Runs b ds := by
  obtain ⟨log, trace⟩ := Option.isSome_iff_exists.mp ok
  refine ⟨issue link trace, ?_⟩
  intro t run
  rw [link.events]
  exact played link trace run

end MVCC.TypedCalls
