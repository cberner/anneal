-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import GuardRefuteBase

/-!
# Negative Refutations for the Steps That Call `align_offset`

Exercises the other guards of `ci/guard_mutation/mir_align_offset.toml`: how
Profile v2 and the Tree Borrows machine choose a result, and that a program with
this call has no claim of undefined behavior. `AlignOffsetRefutations` has the
results.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

attribute [local instance] littleEndian
attribute [local instance] lp64Layout

private def aoUsize : MirTy := .int .isize false

private def aoByte : MirTy := .int .i8 false

private def aoMax : Nat := Nat.pow 2 64 - 1

private noncomputable def aoNum (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- Sixteen bytes with the alignment 8. -/
private def aoMem : MemoryState :=
  { allocations := [
      { allocId := 1, alignLog2 := 3, mutability := .mut
        bytes := List.replicate 16 (.init 0 none) }]
    nextAllocId := 2 }

/-! ## The step of Profile v2 -/

private def aoArgs : List Operand := [.copy ⟨1, []⟩, .copy ⟨2, []⟩]

/-- `_0 = _1.align_offset(_2)`, and then the end of the function. -/
private def aoBody (pointee : MirTy) (args : List Operand := aoArgs) : Body :=
  { locals := [aoUsize, .rawPtr .shared pointee, aoUsize]
    argumentCount := 2, identity := "guard::align_offset"
    basicBlocks := [
      { statements := [.nop]
        terminator := .coreCall (.ptrAlignOffset .shared pointee) args
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := [], terminator := .return_ }] }

private def aoProg (body : Body) (version : Nat := 2) : Program :=
  { scope := .unit, pointerWidthBits := 64, mirProfileVersion := version
    bodies := [body] }

private noncomputable def aoFrame (stmtIdx : Nat := 1)
    (dst : LocalSlot := .immediate none) : FrameState :=
  { defId := 0, blockIdx := 0, stmtIdx := stmtIdx
    locals := [dst, .immediate (some (.ptr ⟨some 1, 3, .isize⟩)),
      .immediate (some (aoNum 8))] }

private noncomputable def aoState (frame : FrameState := aoFrame) : State :=
  { frames := [frame], mem := aoMem }

/-- The result of the call, if the machine goes on. -/
private noncomputable def aoResult : StepResult State TerminalOut →
    Except FaultKind (Option LocalSlot)
  | .step ⟨f :: _, _, _⟩ => .ok f.locals.head?
  | .step _ | .done _ => .ok none
  | .fault k => .error k

/-- Guards `step_v2_choice_operands`, `step_v2_choice_place`, and
`step_v2_choice_dead`: a choice goes through the same checks as another call. -/
theorem refute_step_v2_choice :
    let run (body : Body) (frame : FrameState) (c : Choice) :=
      aoResult (evalStepV2Choice (aoProg body) c (aoState frame))
    run (aoBody aoByte) aoFrame 5 = .ok (some (.immediate (some (aoNum 5)))) ∧
      run (aoBody aoByte) aoFrame 0 =
        .ok (some (.immediate (some (aoNum aoMax)))) ∧
      run (aoBody aoByte) (aoFrame (dst := .dead)) 5 = .error .undefined ∧
      run (aoBody aoByte [.copy ⟨1, []⟩, .move ⟨0, []⟩])
        (aoFrame (dst := .immediate (some (aoNum 8)))) 5 =
        .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_choice_valid` and `step_v2_choice_at_end`: each number is a
choice at the call, and only there. -/
theorem refute_step_v2_choice_valid :
    let program := aoProg (aoBody aoByte)
    ValidChoiceV2 program (aoState) 0 ∧ ValidChoiceV2 program (aoState) 5 ∧
      ¬ ValidChoiceV2 program (aoState (aoFrame (stmtIdx := 0))) 5 :=
  ⟨.inl rfl, .inr rfl, nofun⟩

/-! ## The step under Tree Borrows -/

private noncomputable def aoStateTb (frame : FrameState := aoFrame) : StateTb :=
  { frames := [{
      frameId := 1, frame := frame, localTags := [.none, .none, .none] }]
    nextFrameId := 2, nextTag := 1
    tbState := { frames := [], allocTrees := [] }
    memTags := [], allocRootTags := [], mem := aoMem }

private noncomputable def aoResultTb : StepResult StateTb TerminalOut →
    Except FaultKind (Option LocalSlot)
  | .step st =>
    .ok (match st.frames with
      | f :: _ => f.frame.locals.head?
      | [] => none)
  | .done _ => .ok none
  | .fault k => .error k

/-- A type whose size only the sequential Profile v2 knows. -/
private def aoSeq : MirTy := .option (.ref .shared aoByte)

/-- Guards `align_offset_tb_choice`, `align_offset_tb_aliased`,
`align_offset_tb_indirect`, `align_offset_tb_place`, `align_offset_tb_dead`, and
`align_offset_tb_size`: the choice `c + 1` is the choice `c` of the call. The
choice `0` is the step of the machine without choices, which refuses it. -/
theorem refute_align_offset_tb :
    let run (body : Body) (frame : FrameState) (c : Choice) :=
      aoResultTb (evalStepTbWith (aoProg body 3) {} c (aoStateTb frame))
    run (aoBody aoByte) aoFrame 6 = .ok (some (.immediate (some (aoNum 5)))) ∧
      run (aoBody aoByte) aoFrame 1 =
        .ok (some (.immediate (some (aoNum aoMax)))) ∧
      run (aoBody aoByte) aoFrame 0 = .error .unsupported ∧
      run (aoBody aoByte) (aoFrame (dst := .dead)) 6 = .error .undefined ∧
      run (aoBody aoByte [.copy ⟨1, []⟩, .move ⟨0, []⟩])
        (aoFrame (dst := .immediate (some (aoNum 8)))) 6 =
        .error .unsupported ∧
      run (aoBody aoByte) (aoFrame (dst := .indirect ⟨1, 0⟩)) 6 =
        .error .unsupported ∧
      run (aoBody aoSeq) (aoFrame) 6 = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `align_offset_tb_valid` and `align_offset_tb_at_end`: at the call
there is every choice but `0`, and elsewhere only `0`. -/
theorem refute_align_offset_tb_valid :
    let program := aoProg (aoBody aoByte) 3
    let before := aoStateTb (aoFrame (stmtIdx := 0))
    ValidChoiceTb program aoStateTb 1 ∧ ValidChoiceTb program aoStateTb 6 ∧
      ¬ ValidChoiceTb program aoStateTb 0 ∧ ValidChoiceTb program before 0 ∧
      ¬ ValidChoiceTb program before 1 :=
  ⟨nofun, nofun, fun h => h rfl, rfl, nofun⟩

/-! ## Claims of undefined behavior -/

/-- Guard `align_offset_inexact`: no run of a program with this call shows that
the program has undefined behavior, because the model also has results that no
address gives. -/
theorem refute_align_offset_inexact :
    let other : Body := { aoBody aoByte with
      basicBlocks := [{ statements := [], terminator := .return_ }] }
    programChoicesExactV2 (aoProg (aoBody aoByte)) = false ∧
      programChoicesExactV2
        { aoProg other with bodies := [other, aoBody aoByte] } = false ∧
      programChoicesExactV2 (aoProg other) = true :=
  ⟨rfl, rfl, rfl⟩

end GuardMutation
