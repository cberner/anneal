-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Boundary
import RunsForeverSanity

/-!
# Negative Refutation for Tree Borrows Runs That Never End

The machine asks at every end of a run what the run has done to the memory of
its caller. For a run without an end, the claims ask it themselves.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `end_run_endless`: every state of a run that never ends counts. The
run here got `flag: &mut bool`. After its start, it goes to a state in which it
has used the byte next to `*flag`, and stays there. -/
theorem refute_end_run_endless :
    let memory := [endMemory 1 [1, 1]]
    ¬ EndlessRunsKeptTb (runs := watchedRuns)
      (fun _ next => next = .step (endlessState memory)) endlessProgram {}
      ⟨[endPtr 1], ⟨memory⟩⟩ := by
  intro memory h
  have h : tbUsesKept [] (endlessState memory) = true := h
    (fun n => match n with
      | 0 => endlessStart memory
      | _ => endlessState memory)
    rfl (fun _ => rfl) 1
  cases h

end GuardMutation
