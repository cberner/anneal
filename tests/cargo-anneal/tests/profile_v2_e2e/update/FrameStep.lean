-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameStore
import Init.RCases
import FrameRunSpec

namespace Update.Frame
open Trusted.MirAst Dispatch

def SameExit (x y : Regs × Exit) := Extends x.1 y.1 ∧ x.2 = y.2

namespace Extends
variable {s t : Regs}

theorem transfer (h : Extends s t) (op : Transfer) :
    Follows SameExit (op.run s) (op.run t) := by
  induction op generalizing s t with
  | unhandled => exact Follows.none
  | stop e => exact Follows.done ⟨h, rfl⟩
  | need i _ ih =>
    rw [Transfer.run, Transfer.run]
    exact Follows.seq (h i) fun v => ih v h
  | value o _ ih =>
    rw [Transfer.run, Transfer.run]
    exact Follows.seq (h.arg o) fun v => ih v h
  | args os _ ih =>
    rw [Transfer.run, Transfer.run]
    exact Follows.seq (h.args os) fun v => ih v h
  | resolve vs _ ih =>
    rw [Transfer.run, Transfer.run]
    exact Follows.seq (h.resolved vs) fun v => ih v h
  | write i v _ ih => exact ih (h.set i (some v))
  | clear i _ ih => exact ih (h.set i none)

theorem step (h : Extends s t) (b : Body) (pc : Nat) :
    Follows SameExit (Dispatch.step b pc s) (Dispatch.step b pc t) := by
  rw [Dispatch.step, Dispatch.step]
  apply Follows.seq (Keeps.same b.basicBlocks[pc]?)
  intro block
  intro r ran
  cases a : statements s block.statements with
  | none => rw [a] at ran; cases ran
  | some u =>
    obtain ⟨v, eq, ext⟩ := h.block _ a
    rw [a] at ran
    rw [eq]
    exact ext.transfer (Dispatch.transfer block.terminator) ran

end Extends
end Update.Frame
