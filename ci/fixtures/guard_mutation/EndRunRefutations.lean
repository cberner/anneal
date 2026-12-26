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
import Trusted.MirSemantics.Step
import RunEndTbSanity

/-!
# Negative Refutations for the Steps That End a Tree Borrows Run

The machine asks `tbCallerSafe` at every end of a run, with the arguments of the
run and with every body that it has entered. `RunEndTbRefutations` has the rules
of `tbCallerSafe` itself. The probes in
`tests/differential/tests/differential_oracle/run_end_tb_probes.rs` run Rust
functions that end in the ways that these rules refuse.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-! ## The ends of a run -/

/-- How a run ends. -/
private inductive RunEnd where
  | returned
  | unwound
  | unsupported
  | other

private def endOf : StepResult StateTb (TerminalOut × StateTb) → RunEnd
  | .done (.returned _, _) => .returned
  | .done (.unwound _, _) => .unwound
  | .fault .unsupported => .unsupported
  | _ => .other

/-- `fn(flag: &mut bool) -> ret { .. }` -/
private def endBody (ret : MirTy) : Body :=
  { argumentCount := 1
    identity := "guard::end_run"
    locals := [ret, endMut .bool]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def endProgram (ret : MirTy) : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    hasLocalPanicHandler := false
    bodies := [endBody ret] }

/-- The end of a run that set `*flag` to `byte`. -/
private noncomputable def flagState (byte : UInt8) : StateTb :=
  let st := endState [endMut .bool] [endPtr 1] [endMemory 1 [1]]
    [endMemory 1 [byte]]
  { st with
    nextFrameId := 2
    tbState :=
      { st.tbState with frames := [{ frameId := 1, protectedTags := [] }] } }

/-- Return `value` with the tag `tag` at the end of the run. -/
private noncomputable def returnEnd (byte : UInt8) (ret : MirTy := .unit)
    (value : Val := .unit) (tag : TbTagVal := .none) : RunEnd :=
  endOf (evalTerminatorTb (endProgram ret) {} (endBody ret)
    { statements := [], terminator := .return_ }
    { frameId := 1
      frame := {
        defId := 0
        blockIdx := 0
        stmtIdx := 0
        locals := [.immediate (some value), .immediate (some (endPtr 1))] }
      localTags := [tag, .none] } []
    (flagState byte) .unwind false false)

/-- Guards `end_run_checked` and `end_run_return`: a `bool` is 0 or 1. -/
theorem refute_end_run_return :
    returnEnd 0 = .returned ∧ returnEnd 2 = .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_unwind`: a caller that catches a panic has the same
references. -/
theorem refute_end_run_unwind :
    let unwinds (byte : UInt8) :=
      endOf (propagateUnwindTb (endProgram .unit) (flagState byte) [])
    unwinds 1 = .unwound ∧ unwinds 2 = .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_returned_value`: a run may not return `flag` as a
`&mut u8`. -/
theorem refute_end_run_returned_type :
    let returns (ty : MirTy) :=
      returnEnd 1 (endMut ty) (endPtr 1) (.ptrTag (some 1))
    returns .bool = .returned ∧ returns endByte = .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_records_args`: a run starts with a record of its
arguments. -/
theorem refute_end_run_records_args :
    (match initStateTbWith (endProgram .unit) {}
        ⟨[endPtr 1], ⟨[endMemory 1 [1]]⟩⟩ with
    | .ok st => some st.run
    | .error _ => none) =
      some { (flagState 1).run with mayBreakRefs := false } :=
  rfl

/-! ## Bodies that can break a reference -/

private def runBody (locals : List MirTy) (vtables : List VTableDesc := [])
    (statements : List StatementKind := [])
    (terminator : TerminatorKind := .return_) : Body :=
  { argumentCount := 1
    identity := "guard::end_run"
    locals := locals
    basicBlocks := [{ statements := statements, terminator := terminator }]
    vtables := vtables }

private def rawTy : MirTy := .rawPtr .mut (.int .i64 false)

private def runProgram (bodies : List Body) (vtables : List VTableDesc := []) :
    Program :=
  { scope := .unit
    bodies := bodies
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 3
    vtables := vtables }

/-- Guard `end_run_body_raw`: a body with a raw pointer anywhere in a local can
break references. -/
theorem refute_end_run_body_raw :
    let holder : MirTy := .struct_
      { id := 1, size := 8, alignLog2 := 3, fieldOffsets := [0] } [rawTy]
    let has (ty : MirTy) := bodyMayBreakRefsTb (runBody [.unit, .unit, ty])
    has rawTy = true ∧ has holder = true ∧ has (endShared holder) = true ∧
      has (.vec rawTy) = true ∧ has (endMut endByte) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `end_run_body_slice` and `end_run_body_slice_mut`: so can a body that
makes a slice from a constant pointer. -/
theorem refute_end_run_body_slice :
    let calls (op : CoreCallOp) := bodyMayBreakRefsTb (runBody [.unit, .unit] []
      [] (.coreCall op [] ⟨0, []⟩ none .continue_))
    calls (.sliceFromRawParts endByte) = true ∧
      calls (.sliceFromRawPartsMut endByte) = true ∧ calls .sliceLen = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `end_run_body_transmute` and `end_run_body_transmute_fn`: and so can
a body that makes a reference, a `Box`, a `Vec`, or a function pointer with
`transmute`. -/
theorem refute_end_run_body_transmute :
    let makes (ty : MirTy) :=
      bodyMayBreakRefsTb (runBody [.unit, .unit, ty] []
        [.assign ⟨2, []⟩ (.cast .transmute (.copy ⟨1, []⟩) ty)])
    makes (endShared .bool) = true ∧ makes (.option (endShared .bool)) = true ∧
      makes (.box .bool) = true ∧ makes (.vec .bool) = true ∧
      makes (.fnPtr 1) = true ∧ makes (.int .isize false) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_first_body`: the first body of a run counts. -/
theorem refute_end_run_first_body :
    let breaks (locals : List MirTy) :=
      match initStateTbWith (runProgram [runBody locals]) { bodyMeta := [] }
          ⟨[.unit], ⟨[]⟩⟩ with
      | .ok st => some st.run.mayBreakRefs
      | .error _ => none
    breaks [.unit, .unit, rawTy] = some true ∧
      breaks [.unit, .unit] = some false :=
  ⟨rfl, rfl⟩

/-- A state in which no body that can break a reference was entered yet. -/
private noncomputable def safeState : StateTb :=
  let cm : CallerMemory := ⟨[{
    allocId := 1, alignLog2 := 2, mutability := .mut
    bytes := List.replicate 4 (.init 7 none), live := true }]⟩
  { frames := [], nextFrameId := 2, nextTag := 2
    tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
    memTags := [], allocRootTags := [(1, 1)], callerMem := cm
    mem := entryMemoryWithCaller cm }

/-- Guards `end_run_enter` and `end_run_enter_keeps`: a called body counts too,
also after it has returned. -/
theorem refute_end_run_enter :
    let breaks (locals : List MirTy) (before : Bool) :=
      let st := { safeState with run := { mayBreakRefs := before } }
      (tbEnterBody (runBody locals) st).run.mayBreakRefs
    breaks [.unit, .unit, rawTy] false = true ∧
      breaks [.unit, .unit] true = true ∧
      breaks [.unit, .unit] false = false :=
  ⟨rfl, rfl, rfl⟩

/-- The frame of body 0 with the arguments `vals` and no result yet. -/
private def runFrame (vals : List (Val × TbTagVal)) : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := .immediate none :: vals.map fun x => .immediate (some x.1)
    }
    localTags := .none :: vals.map (·.2) }

private def breaksAfter : StepResult StateTb TerminalOut → Option Bool
  | .step st => some st.run.mayBreakRefs
  | _ => none

private def wordTy : MirTy := .int .i32 false

/-- Guards `end_run_call` and `end_run_call_indirect`: both kinds of calls
record what the callee can do. -/
theorem refute_end_run_call :
    let callee := runBody [.unit, wordTy, rawTy]
    let caller := runBody [.unit, .fnPtr 1, wordTy]
    let args : List (Val × TbTagVal) :=
      [(.ptr ⟨some 0, 2, .isize⟩, .none), (.scalar ⟨.i32, false, 7⟩, .none)]
    let prog := runProgram [caller, callee]
    let frame := runFrame args
    breaksAfter (evalCallTb { bodyMeta := [] } prog caller frame [] safeState 1
        [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_) = some true ∧
      breaksAfter (evalCallIndirectTb { bodyMeta := [] } prog caller frame []
        safeState .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0)
          .continue_) = some true :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_call_virtual`: a call through a trait object does too. -/
theorem refute_end_run_call_virtual :
    let self : MirTy := .struct_
      { id := 1, size := 4, alignLog2 := 2, fieldOffsets := [0] } [wordTy]
    let vtable : VTableDesc :=
      { traitId := 0, concreteTy := self, size := 4, alignLog2 := 2
        methods := [{ slotIdx := 0, callee := 1, requiresMut := true }] }
    let callee := runBody [.unit, .ref .mut self, rawTy] [vtable]
    let caller := runBody [.unit, .ref .mut (.dynTrait 0)] [vtable]
    let frame := runFrame [(.dynPtr ⟨some 1, 0, .isize⟩ 0, .ptrTag (some 1))]
    breaksAfter (evalVtableCallTb { bodyMeta := [] }
      (runProgram [caller, callee] [vtable]) caller frame [] safeState 0 0
        [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_) = some true :=
  rfl

end GuardMutation
