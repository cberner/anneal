-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExitSteps

namespace Update.Machine.Caller.ReturnSlot
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ : Type} {e : Engine σ} {id : Nat} {x : σ}

private theorem noCall {y name} (atEnd : ReturnsAt e id x) (call : Called e x y name) :
    False := by
  obtain ⟨f, b, bb, frame, _, _, body, block, _, term⟩ := atEnd
  obtain ⟨g, c, bc, _, _, _, active, _, ground, head, _, action, _⟩ := call
  rw [frame] at active
  cases active
  rw [body] at ground
  cases ground
  rw [block] at head
  cases head
  rw [term] at action
  cases action

theorem checkedExit : Law := by
  intro id σ e reader installed h x out atEnd depth run
  have reports : Reports (fun u => u) (reader x) (e.tick x) := by
    cases installed with
    | ordinary => exact ordinary atEnd depth
    | borrows => exact borrowed atEnd depth
  cases run with
  | stop last =>
    rw [last] at reports
    obtain ⟨_, same, view⟩ := reports
    cases same
    exact ⟨last, view⟩
  | more step _ =>
    rw [step] at reports
    exact False.elim reports
  | leaf called => exact False.elim (noCall atEnd called)

end Update.Machine.Caller.ReturnSlot
