-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2
public import Anneal.MirSymExec.V2.Canaries.Common

/-!
# Failure-Reason Canaries (`Anneal.MirSymExec.V2.Canaries.FailureReasons`)

Pins the reason `symExecTreeV2` reports when it fails: the block and
statement where fuel ran out, the state of a local an operand could not read,
and a call to a function that is not a cut. The last canaries show
`SymExecOkV2`, which puts the reason in the failing goal.
-/

public section

namespace Anneal.MirSymExec.V2.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2

/-- Two blocks of `nop`s. Fuel pays for each statement and terminator, so
four units run out after `bb0[0]`, `bb0[1]`, the `goto`, and `bb1[0]`. -/
@[expose] def fuelTwoBlocksBody : Body :=
  mkCanaryBody "canary::fuel_two_blocks" [.unit] 0
    [ { statements := [.nop, .nop], terminator := .goto 1 }
    , { statements := [.nop, .nop], terminator := .return_ } ]

/-- Fuel exhaustion names the block and statement it stopped at. -/
theorem canary_why_outOfFuel_position :
    symExecTreeV2 fuelTwoBlocksBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 fuelTwoBlocksBody) [] =
      .error (.outOfFuel 1 1) := rfl

@[expose] def readDeadBody : Body :=
  mkCanaryBody "canary::read_dead" [u8Ty, u8Ty] 1
    [ { statements :=
          [.storageDead 1, .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .return_ } ]

/-- Reading a local after `StorageDead` reports that the local is dead. -/
theorem canary_why_operand_localDead :
    symExecTreeV2 readDeadBody SymCutConfigV2.empty 8
        (initSymFrameV2 0 readDeadBody) [] =
      .error (.unsupportedStmt (.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩)))
        (.operand (.copy ⟨1, []⟩) (.localDead 1))) := rfl

@[expose] def readUninitBody : Body :=
  mkCanaryBody "canary::read_uninit" [u8Ty, u8Ty, u8Ty] 1
    [ { statements :=
          [.storageLive 2, .assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
        terminator := .return_ } ]

/-- Reading a live local that was never assigned reports that it is
uninitialized. -/
theorem canary_why_operand_localUninit :
    symExecTreeV2 readUninitBody SymCutConfigV2.empty 8
        (initSymFrameV2 0 readUninitBody) [] =
      .error (.unsupportedStmt (.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩)))
        (.operand (.copy ⟨2, []⟩) (.localUninit 2))) := rfl

@[expose] def callUncutBody : Body :=
  mkCanaryBody "canary::call_uncut" [u8Ty, u8Ty] 1
    [ { statements := []
        terminator :=
          .call 7 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ }
    , { statements := [], terminator := .return_ } ]

/-- A call to a function missing from `cutCalls` names the callee. -/
theorem canary_why_callNotCut :
    symExecTreeV2 callUncutBody SymCutConfigV2.empty 8
        (initSymFrameV2 0 callUncutBody) [] =
      .error (.unsupportedTerm
        (.call 7 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_)
        (.callNotCut 7)) := rfl

/-- The same call succeeds once its callee is a cut. -/
theorem canary_why_callCut_ok :
    SymExecOkV2 (symExecTreeV2 callUncutBody { cutCalls := [7] } 8
      (initSymFrameV2 0 callUncutBody) []) := by
  intro _
  dsimp

/-- `SymExecOkV2` cannot be proved for a failing run: its goal after
`intro` is the uninhabited `SymExecFailedV2 e`. -/
theorem canary_why_notOk_callNotCut :
    ¬ SymExecOkV2 (symExecTreeV2 callUncutBody SymCutConfigV2.empty 8
      (initSymFrameV2 0 callUncutBody) []) :=
  fun h => nomatch h ()

end Anneal.MirSymExec.V2.Canaries

end
