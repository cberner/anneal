-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplaceStart
import ReplaceState
import CallBoundary
import SlotStep
import RedbKernel

namespace Replace
open Trusted.MirSemantics Update.Machine CallPause

-- Stop after the same page grant as the independent raw execution.
-- Match the whole machine at that point, including suspended frames,
-- scratch allocations and dead slots. No slot is omitted.
def acquired (s : State) :=
  match s.frames with
  | f :: _ => f.defId == 137 && f.blockIdx == 65 && f.stmtIdx == 0
  | _ => false

-- Locate the call instruction after its argument evaluations.
private noncomputable def seek : Nat → State → Option State
  | 0, _ => none
  | n + 1, s => do
    let f ← s.frames.head?
    if f.defId == 84 && f.blockIdx == 5 then
      let block ← WriteSeq.body_84.basicBlocks[(5 : Nat)]?
      if Nat.beq f.stmtIdx block.statements.length then return s
    seek n (← EditCheck.proceed engine resume s)

noncomputable def start : Option State :=
  match engine.boot input with
  | .ok x => seek 320 x
  | _ => none

theorem located : origin task method init = start := by
  redb_kernel_refl

noncomputable def reach (x : State) :=
  if Nat.beq (test.e.depth x) 3 then untilAt test 3 acquired 2440 x else none

theorem point : start.bind reach = some taken := by
  unfold reach test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

end Replace
