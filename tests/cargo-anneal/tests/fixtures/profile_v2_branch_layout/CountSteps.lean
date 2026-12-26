-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import ReadMir
import Anneal.MirWp.TbFraming
import Anneal.MirWp.V2ReturnMem

namespace CountSteps
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp ReadMir Spec

private abbrev usize := MirTy.int .isize false
private abbrev countField : Place := ⟨1, [.deref, .field 3 usize]⟩

private abbrev locals (p : PtrVal) : List LocalSlot :=
  [.immediate none, .immediate (some (.ptr p))]

private abbrev tags (tag : Nat) : List TbTagVal :=
  [.none, .ptrTag (some tag)]

private abbrev returnLocals (p : PtrVal) (count : Nat) : List LocalSlot :=
  [.immediate (some (word count)), .immediate (some (.ptr p))]

private abbrev entry (p : PtrVal) (tag : Nat) : FrameTb :=
  FrameTb.mk 1
    { defId := 3, blockIdx := 0, stmtIdx := 0, locals := locals p } (tags tag)

private abbrev ready (p : PtrVal) (tag count : Nat) : FrameTb :=
  FrameTb.mk 1
    { defId := 3, blockIdx := 0, stmtIdx := 1, locals := returnLocals p count }
    (tags tag)

variable {st : StateTb} {p : PtrVal} {id tag count : Nat}

private theorem commit_read {off : Nat}
    (hprov : tbCheckMemProvOk st.mem id off 8 usize (word count) = true)
    (haccess : miriPerformRangedAccess st.tbState id tag off 8 .read
      .visitChildrenOfAccessed = .ok st₂) :
    tbCommitMemRead st st.mem usize id off (some tag)
      (some (word count)) false = .ok (.none, { st with tbState := st₂ }) := by
  unfold tbCommitMemRead
  rw [show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl]
  dsimp only [tbAccessMem]
  rw [haccess]
  dsimp only
  rw [hprov]
  rfl

theorem read_field {tys : List MirTy} {ls : List LocalSlot}
    {ts : List TbTagVal}
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 =
      some (.immediate (some (.ptr p))))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (.ptrTag (some tag)))
    (halloc : p.allocId = some id)
    (hread : readPlaceV2 tys ls st.mem false countField =
      .ok (usize, some (word count), ls, st.mem))
    (hprov : tbCheckMemProvOk st.mem id (p.offsetBytes.toNat + 48) 8 usize
      (word count) = true)
    (haccess : miriPerformRangedAccess st.tbState id tag
      (p.offsetBytes.toNat + 48) 8 .read .visitChildrenOfAccessed = .ok st₂) :
    readPlaceTb tys ls ts st false countField =
      .ok (usize, some (word count), .none, ls, ts,
        { st with tbState := st₂ }) := by
  unfold readPlaceTb
  dsimp only [countField]
  rw [ty, val, tv]
  -- Tree Borrows computes the access range independently of the value
  -- returned by the Profile v2 read.
  have hfield : projectMemoryLayoutV2 ty_2 [.field 3 usize] =
      .ok (usize, 48) := rfl
  simp only [readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2,
    consResolvedProjV2, tbCheckDowncastProjs, projsHaveDowncastV2,
    Bool.not_false, ite_prop_true True.intro,
    ite_bool_false (b := false) rfl, hread, halloc, List.isEmpty, hfield]
  dsimp only [Option.getD, tbExtractPtrTag?]
  rw [commit_read hprov haccess]

private theorem write_value (hcount : count < 18446744073709551616) :
    writePlaceDestTb (locals p) (tags tag) st ⟨.local 0, none⟩ usize
      (word count) .none = .ok (returnLocals p count, tags tag, st) := by
  have hv : checkValV2 (word count) usize = true :=
    checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_ofNat_of_lt .isize hcount⟩
  unfold writePlaceDestTb writePlaceDestV2
  rw [hv]
  rfl

private theorem step_assign
    (hframes : st.frames = [entry p tag])
    (hcount : count < 18446744073709551616)
    (hread : readPlaceTb body_3.locals (locals p) (tags tag) st false
      countField = .ok (usize, some (word count), .none, locals p, tags tag,
        { st with tbState := st₂ })) :
    evalStepTbWithState (entryProgForBody program 3) tbProgramMeta 0 st =
      .step { st with frames := [ready p tag count], tbState := st₂ } := by
  have hcopy : evalRvalueTb body_3.tbMeta (some 0) body_3.locals (locals p)
      (tags tag) st usize (.use (.copy countField)) body_3.vtables =
      .ok (word count, .none, locals p, tags tag,
        { st with tbState := st₂ }) := by
    unfold evalRvalueTb
    dsimp only [evalOperandToSlotTb]
    rw [hread]
    rfl
  unfold evalStepTbWithState
  rw [hframes]
  change tbContinueStep (evalStatementTb body_3.tbMeta body_3 (entry p tag)
    [] st (.assign ⟨0, []⟩ (.use (.copy countField)))) = _
  simp only [evalStatementTb,
    show placeStaticTyV2 body_3.locals ⟨0, []⟩ = some usize from rfl,
    resolvePlaceDestTb, entry, FrameTb.mk, List.isEmpty,
    ite_prop_true True.intro, hcopy, write_value hcount]
  rfl

private theorem step_return
    (hframes : st.frames = [ready p tag count])
    (hcm : validCallerMemory st.callerMem = true)
    (hmem : st.mem = entryMemoryWithCaller st.callerMem)
    (hexit : miriExitCallFrame st.mem st.tbState 1 = .ok st₃) :
    evalStepTbWithState (entryProgForBody program 3) tbProgramMeta 0 st =
      .done (.returned ⟨word count, st.callerMem⟩,
        { st with frames := [], tbState := st₃ }) := by
  have hclean : tbExitFrameAndClean st 1 (returnLocals p count) =
      .ok { st with tbState := st₃ } := by
    unfold tbExitFrameAndClean
    rw [hexit]
    rfl
  unfold evalStepTbWithState
  rw [hframes]
  change evalTerminatorTb (entryProgForBody program 3) body_3.tbMeta body_3
    ⟨[.assign ⟨0, []⟩ (.use (.copy countField))], .return_, false⟩
    (ready p tag count) [] st program.panicStrategy program.hasLocalPanicHandler
    program.overflowChecks = _
  simp only [evalTerminatorTb,
    show Trusted.MirSemantics.getElem? body_3.locals 0 = some usize from rfl,
    show tbReadRetLocal st usize (ready p tag count) =
      .ok (word count, .none, st) from rfl]
  dsimp only [ready, FrameTb.mk]
  rw [hclean]
  change StepResult.done (TerminalOut.returned ⟨word count,
    extractReturnMemoryV2 st.callerMem st.mem (returnLocals p count)⟩,
    { st with frames := [], tbState := st₃ }) = _
  rw [hmem, extractReturnMemoryV2_entry_eq _ hcm]

/-- Run the captured `LeafAccessor::num_pairs` from its initialized frame.
The read can update the borrow tree. Both locals stay immediate, so the
frame exits without freeing any stack allocations. -/
theorem steps
    (hframes : st.frames = [FrameTb.mk 1
      { defId := 3, blockIdx := 0, stmtIdx := 0,
        locals := initLocalsLoop body_3 [.ptr p] 0 body_3.locals }
      [.none, .ptrTag (some tag)]])
    (hcm : validCallerMemory st.callerMem = true)
    (hmem : st.mem = entryMemoryWithCaller st.callerMem)
    (halloc : p.allocId = some id)
    (hcount : count < 18446744073709551616)
    (hread : let ls := initLocalsLoop body_3 [.ptr p] 0 body_3.locals
      readPlaceV2 body_3.locals ls st.mem false
        ⟨1, [.deref, .field 3 (.int .isize false)]⟩ =
      .ok (.int .isize false, some (word count), ls, st.mem))
    (hprov : tbCheckMemProvOk st.mem id (p.offsetBytes.toNat + 48) 8
      (.int .isize false) (word count) = true)
    (haccess : miriPerformRangedAccess st.tbState id tag
      (p.offsetBytes.toNat + 48) 8 .read .visitChildrenOfAccessed = .ok st₂)
    (hexit : miriExitCallFrame st.mem st₂ 1 = .ok st₃) :
    ∃ next,
      evalStepTbWith (entryProgForBody program 3) tbProgramMeta 0 st =
        .step next ∧
      evalStepTbWith (entryProgForBody program 3) tbProgramMeta 0 next =
        .done (.returned ⟨word count, st.callerMem⟩) := by
  have hfield := read_field (ts := tags tag) rfl rfl rfl halloc hread hprov haccess
  let next := { st with frames := [ready p tag count], tbState := st₂ }
  refine ⟨next, ?_, ?_⟩
  · unfold evalStepTbWith
    rw [step_assign hframes hcount hfield]
  · unfold evalStepTbWith
    rw [step_return (st := next) (p := p) (tag := tag) (count := count)
      rfl hcm hmem hexit]

end CountSteps
