-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyDeferred
import EarlyDurableProof

namespace MVCC.EarlyTurns
open Flow TypedCalls ReturnCode MirView TypedSteps WorkerLoop

theorem law : Law := by
  intro n r e possible
  have run : Ends (body e.mode) watch (entry 0 (path n r e)) (seen e) (calls n r e) := by
    cases mode : e.mode with
    | immediate =>
      rw [← mode]
      exact Durable.execution _ _ _ mode possible
    | deferred =>
      rw [← mode]
      exact Deferred.execution _ _ _ mode
  obtain ⟨t, steps, out, log⟩ := run
  have ran := (iffUses _ _ _).mp steps
  refine ⟨⟨t, ran⟩, ?_⟩
  intro u other
  cases ((TypedSteps.law _).2 _).2 t u ran other
  have result := classified out log
  exact ⟨result.1, result.2, log⟩

end MVCC.EarlyTurns
