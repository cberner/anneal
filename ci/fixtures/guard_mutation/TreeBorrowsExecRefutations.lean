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
import Trusted.MirSemantics.Memory
import Trusted.MirSemantics.TreeBorrows
import Trusted.MirSemantics.State
import Trusted.MirSemantics.Step

/-!
# Negative Refutations for Profile v3 Tree Borrows `State`/`Step` Guards

Exercises key Tree Borrows execution-hook soundness and fail-closed admission
guards in `Trusted.MirSemantics.State` and `Trusted.MirSemantics.Step`:

- `tbAccessMem`: missing provenance tag (`tagOpt = none`) on a backed
  allocation faults `.undefined`.
- `initStateTbWith`: invalid entry reference (`!entryRefsValidTb`) faults
  `.undefined`.
- `evalTerminatorTb` (`.coreCall`): enforces `coreCallOperandsAdmittedV2`
  (rejecting `mem::replace` when `dst` is `.indirect`).
- `evalTerminatorTb` (root `.return_`): rejects overlapping returned `&mut`
  values (`!spansPairwiseDisjoint`) and rejects missing protector frames
  (`miriExitCallFrame` error) as `.undefined`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

-- The machine on which these guards are checked.
attribute [instance] littleEndian
attribute [instance] lp64Layout

private noncomputable def emptyTbState : StateTb :=
  { frames := []
    nextFrameId := 1
    nextTag := 1
    tbState := { frames := [], allocTrees := [] }
    memTags := []
    allocRootTags := []
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 1, allocations := [] } }

/-- Guard `tb_access_mem_none_tag_ub`: backed allocation access with
`tagOpt = none` must fault `.undefined`. -/
theorem refute_tb_access_mem_none_tag_ub :
    tbAccessMem emptyTbState (some 1) none 0 1 .read = .error .undefined :=
  rfl

private def badRefProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 1
      isUnsafe := false
      identity := "guard::tb_bad_ref"
      locals := [.unit, .ref .shared (.int .i32 false)]
      basicBlocks := [{ statements := [], terminator := .return_ }]
    }] }

private def badRefAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 2
    mutability := .mut
    bytes := List.replicate 8 (AllocByte.init 0 none)
    live := true }

private def badRefQuery : Query :=
  { args := [.ptr ⟨some 1, 1, .isize⟩], callerMem := ⟨[badRefAlloc]⟩ }

/-- Guard `tb_init_state_rejects_bad_entry_refs`: `initStateTbWith` rejects
misaligned entry references (even when live and in-bounds for retagging) as
`.error .undefined`. -/
theorem refute_tb_init_state_rejects_bad_entry_refs :
    initStateTbWith badRefProg { bodyMeta := [] } badRefQuery =
      .error .undefined :=
  rfl

private def coreCallIndirectDstBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_core_call_dst"
    locals := [
      .box (.int .i8 false),
      .ref .mut (.box (.int .i8 false)),
      .box (.int .i8 false)
    ]
    basicBlocks := [{
      statements := []
      terminator :=
        .coreCall (.memReplace (.box (.int .i8 false)))
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_
    }] }

private def coreCallIndirectFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate none, .immediate none]
    }
    localTags := [.none, .none, .none] }

private def dummyTbProg (b : Body) : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [b] }

/-- Guard `tb_core_call_operands_admitted`: `evalTerminatorTb` `.coreCall`
fails closed `.fault .unsupported` when `coreCallOperandsAdmittedV2` is false
(here `mem::replace` copying a `Box<u8>` operand). -/
theorem refute_tb_core_call_operands_admitted :
    evalTerminatorTb (dummyTbProg coreCallIndirectDstBody) { localFacts := [] }
        coreCallIndirectDstBody
        { statements := []
          terminator :=
            .coreCall (.memReplace (.box (.int .i8 false)))
              [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ }
        coreCallIndirectFrame [] emptyTbState .unwind false false =
      .fault .unsupported :=
  rfl

private def overlapRetTy : MirTy :=
  .tuple [.ref .mut (.int .i8 false), .ref .mut (.int .i8 false)]

private def overlapRetAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [AllocByte.init 7 none]
    live := true }

private def overlapRetBody : Body :=
  { argumentCount := 0
    isUnsafe := true
    identity := "guard::tb_overlap_ret"
    locals := [overlapRetTy]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def overlapRetFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate (some (.tuple [
        .ptr ⟨some 1, 0, .isize⟩,
        .ptr ⟨some 1, 0, .isize⟩]))]
    }
    localTags := [.seq [.ptrTag (some 1), .ptrTag (some 1)]] }

private noncomputable def overlapRetState : StateTb :=
  { frames := [overlapRetFrame]
    nextFrameId := 2
    nextTag := 2
    tbState :=
      miriInitAllocTree
        { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := [] }
        1 1 1
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[overlapRetAlloc]⟩
    mem := { nextAllocId := 2, allocations := [overlapRetAlloc] } }

/-- Guard `tb_root_return_rejects_overlapping_mut`: returning overlapping
`(&mut u8, &mut u8)` from root `.return_` must fault `.undefined`. -/
theorem refute_tb_root_return_rejects_overlapping_mut :
    evalTerminatorTb (dummyTbProg overlapRetBody) { localFacts := [] } overlapRetBody
        { statements := [], terminator := .return_ }
        overlapRetFrame [] overlapRetState .unwind false false =
      .fault .undefined :=
  rfl

private def unitRetBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_missing_frame_ret"
    locals := [.unit]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def unitRetFrame : FrameTb :=
  { frameId := 99
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate (some .unit)]
    }
    localTags := [.none] }

/-- Guard `tb_root_return_exits_call_frame`: root `.return_` with a missing
protector frame id must fault `.undefined` via `miriExitCallFrame`. -/
theorem refute_tb_root_return_exits_call_frame :
    evalTerminatorTb (dummyTbProg unitRetBody) { localFacts := [] } unitRetBody
        { statements := [], terminator := .return_ }
        unitRetFrame [] emptyTbState .unwind false false =
      .fault .undefined :=
  rfl

private def disabledRetBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_disabled_ret"
    locals := [.ref .mut (.int .i8 false)]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def disabledRetFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    }
    localTags := [.ptrTag (some 2)] }

private noncomputable def disabledRetState : StateTb :=
  { frames := [disabledRetFrame]
    nextFrameId := 2
    nextTag := 3
    tbState := {
      frames := [{ frameId := 1, protectedTags := [] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [{
          offset := 0
          size := 1
          entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .disabled, accessed := true, sifa := .none } }
          ]
        }]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[overlapRetAlloc]⟩
    mem := { nextAllocId := 2, allocations := [overlapRetAlloc] } }

/-- Guard `tb_root_return_retags_ret_val`: returning a `.disabled` `&mut u8`
from root `.return_` must fault `.undefined` via `tbReborrowVal`. -/
theorem refute_tb_root_return_retags_ret_val :
    evalTerminatorTb (dummyTbProg disabledRetBody) { localFacts := [] } disabledRetBody
        { statements := [], terminator := .return_ }
        disabledRetFrame [] disabledRetState .unwind false false =
      .fault .undefined :=
  rfl

private def nestedBoxSlotAlloc : Allocation :=
  { allocId := 2
    alignLog2 := 3
    mutability := .mut
    bytes := List.replicate 8 (AllocByte.init 0 (some 1))
    live := true }

/-- Even without implicit writes, a Vec forces span checking. Allocation
1 holds the vector and 2 the mutable borrow. The shared borrow aliases
the vector, aliases the mutable borrow, or lives in its own allocation. -/
theorem refute_tb_init_state_rejects_vec_overlap :
    let byte := MirTy.int .i8 false
    let body : Body :=
      { argumentCount := 3
        locals := [.unit, .vec byte, .ref .mut byte, .ref .shared byte]
        basicBlocks := [{ statements := [], terminator := .return_ }] }
    let run := fun id =>
      initStateTbWith (dummyTbProg body)
        { bodyMeta := [(0, { implicitWrites := false })] }
        { args := [.vec ⟨some 1, 0, .isize⟩ 1 1, .ptr ⟨some 2, 0, .isize⟩,
                   .ptr ⟨some id, 0, .isize⟩]
          callerMem := ⟨[overlapRetAlloc, { overlapRetAlloc with allocId := 2 },
            { overlapRetAlloc with allocId := 3 }]⟩ }
    run 1 = .error .undefined ∧ run 2 = .error .undefined ∧
    (match run 3 with | .ok _ => true | _ => false) = true :=
  ⟨rfl, rfl, rfl⟩

/-- The Box in slot 2 owns allocation 1. A shared borrow into slot 2
passes the ownership check but overlaps the mutable borrow of the
slot. This exercises span checking when the only owner is nested. -/
theorem refute_tb_init_state_rejects_nested_heap_overlap :
    let byte := MirTy.int .i8 false
    let body : Body :=
      { argumentCount := 2
        locals := [.unit, .ref .mut (.box byte), .ref .shared byte]
        basicBlocks := [{ statements := [], terminator := .return_ }] }
    let run := fun id =>
      initStateTbWith (dummyTbProg body)
        { bodyMeta := [(0, { implicitWrites := false })] }
        { args := [.ptr ⟨some 2, 0, .isize⟩, .ptr ⟨some id, 0, .isize⟩]
          callerMem := ⟨[overlapRetAlloc, nestedBoxSlotAlloc,
            { overlapRetAlloc with allocId := 3 }]⟩ }
    run 1 = .error .undefined ∧ run 2 = .error .undefined ∧
    (match run 3 with | .ok _ => true | _ => false) = true :=
  ⟨rfl, rfl, rfl⟩

private def pairVecTy : MirTy :=
  let view := MirTy.ref .shared (.slice (.int .i8 false))
  .vec (.struct_ ⟨11, 32, 3, [0, 16]⟩ [view, view])

/-- The iterator length fits usize but the destination allocation
would cross isize::MAX. Do not enter the mapper, and preserve the
moved slot in the terminal state. -/
theorem refute_m2_collect_capacity :
    let w := MirTy.int .isize false
    let svc := MirTy.ref .shared (.opaqueHandle ⟨4, 8, 3, []⟩)
    let reader := MirTy.struct_ ⟨5, 32, 3, [0, 8, 16]⟩ [svc, w, .option w]
    let env := MirTy.struct_ ⟨6, 8, 3, [0]⟩ [.ref .shared reader]
    let elem := MirTy.struct_ ⟨7, 8, 3, [0]⟩ [w]
    let ty := MirTy.struct_ ⟨4294967301, 24, 3, [0, 16]⟩ [.range w, env]
    let closure := Val.tuple [.ptr ⟨some 3, 0, .isize⟩]
    let src := Val.tuple [.range 0 1152921504606846976, closure]
    let b : Body := { argumentCount := 0, locals := [.vec elem, ty], basicBlocks := [] }
    let cb : Body :=
      { argumentCount := 2, locals := [elem, .ref .mut env, w], basicBlocks := [] }
    let prog := fun flag =>
      { dummyTbProg b with panicStrategy := .abort, hasLocalPanicHandler := flag }
    let f : FrameState :=
      { defId := 0, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none, .immediate (some src)] }
    let moved : FrameTb :=
      { frameId := 1, frame := { f with locals := [.immediate none, .immediate none] }
        localTags := [.none, .none] }
    let run := fun flag => startCollectV2 (prog flag) .unreachable b f
      emptyTbState.mem ⟨[]⟩ 1 cb [.move ⟨1, []⟩] ⟨0, []⟩ elem 1
    let tree := fun flag => startCollectTb { bodyMeta := [] } (prog flag)
      b moved [] emptyTbState 1 cb [.move ⟨1, []⟩] [(ty, src)] [.seq [.none, .none]]
      ⟨0, []⟩ (.vec elem) 1 .unreachable
    collectPlanV2 false ty (.tuple [.range 9 10, closure]) elem cb =
      some (env, closure, 1) ∧
    run true = .fault .unsupported ∧ run false = .done (.aborted ⟨[]⟩) ∧
    tree true = .fault .unsupported ∧
    tree false = .done (.aborted ⟨[]⟩, { emptyTbState with frames := [moved] }) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def childRecord : MirTy :=
  .struct_ ⟨12, 64, 4, [40, 0, 16]⟩
    [.struct_ ⟨13, 8, 3, [0]⟩ [.int .i64 false],
      .int .i128 false, .option (.vec (.int .i8 false))]

private def childValue (bound : Option Val) : Val :=
  .tuple [.tuple [.scalar ⟨.i64, false, 3⟩], .scalar ⟨.i128, false, 9⟩, .optionVal bound]

private noncomputable def childState : StateTb :=
  let bytes := match encodeValV2 profileV2TargetEndian childRecord
      (childValue (some (.vec ⟨some 3, 0, .isize⟩ 1 1))) with
    | .ok bs => bs
    | .error _ => []
  let h : Allocation :=
    { allocId := 1, alignLog2 := 3, mutability := .mut
      bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 1 1 }
  let old : Allocation :=
    { allocId := 2, alignLog2 := 4, mutability := .mut, bytes := bytes }
  let key : Allocation :=
    { allocId := 3, alignLog2 := 0, mutability := .mut, bytes := [.init 4 none] }
  let tb := miriInitAllocTree emptyTbState.tbState 1 1 24
  let tb := miriInitAllocTree tb 2 2 64
  { emptyTbState with
    nextTag := 4, tbState := miriInitAllocTree tb 3 3 1
    memTags := [⟨1, 8, 2⟩, ⟨2, 24, 3⟩], allocRootTags := [(1, 1), (2, 2), (3, 3)]
    mem := { allocations := [h, old, key], nextAllocId := 4 } }

-- A mapped range can exceed isize::MAX bytes even when its
-- endpoints fit usize. Neither engine may enter the callback.
private noncomputable def overflowAborted :
    StepResult StateTb (TerminalOut × StateTb) → Bool
  | .done (.aborted _, done) =>
    done.tbState.frames.isEmpty &&
      match done.frames with
      | [frame] =>
        match frame.frame.locals with
        | [.immediate none, .immediate none, .immediate none] => true
        | _ => false
      | _ => false
  | _ => false

theorem refute_m2_extend_capacity :
    let w := MirTy.int .isize false
    let svc := MirTy.ref .shared (.opaqueHandle ⟨4, 8, 3, []⟩)
    let reader := MirTy.struct_ ⟨5, 32, 3, [0, 8, 16]⟩ [svc, w, .option w]
    let env := MirTy.struct_ ⟨6, 8, 3, [0]⟩ [.ref .shared reader]
    let ty := MirTy.struct_ ⟨4294967301, 24, 3, [0, 16]⟩ [.range w, env]
    let data := Val.tuple [.ptr ⟨some 5, 0, .isize⟩, usizeScalarVal 1, .optionVal none]
    let bytes := match encodeValV2 profileV2TargetEndian reader data with
      | .ok bs => bs
      | .error _ => []
    let r : Allocation := ⟨4, 3, .shared, bytes, true⟩
    let h : Allocation := ⟨5, 3, .shared, List.replicate 8 (.init 0 none), true⟩
    let mem : MemoryState :=
      { allocations := r :: h :: childState.mem.allocations, nextAllocId := 6 }
    let tb := miriInitAllocTree childState.tbState 4 4 32
    let st : StateTb :=
      { childState with
        mem := mem, nextTag := 6, nextFrameId := 2
        tbState := miriInitAllocTree tb 5 5 8
        memTags := ⟨4, 0, 5⟩ :: childState.memTags
        allocRootTags := (4, 4) :: (5, 5) :: childState.allocRootTags }
    let dst := MirTy.ref .mut (.vec childRecord)
    let recv := Val.ptr ⟨some 1, 0, .isize⟩
    let closure := Val.tuple [.ptr ⟨some 4, 0, .isize⟩]
    let src := Val.tuple [.range 0 18446744073709551615, closure]
    let b : Body := { argumentCount := 0, locals := [.unit, dst, ty], basicBlocks := [] }
    let cb : Body :=
      { argumentCount := 2, locals := [childRecord, .ref .mut env, w], basicBlocks := [] }
    let prog := fun flag =>
      { dummyTbProg b with panicStrategy := .abort, hasLocalPanicHandler := flag }
    let f : FrameState :=
      { defId := 0, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none, .immediate (some recv), .immediate (some src)] }
    let moved : FrameTb :=
      { frameId := 1, frame := { f with locals := List.replicate 3 (.immediate none) }
        localTags := [.none, .none, .none] }
    let args := [Operand.move ⟨1, []⟩, .move ⟨2, []⟩]
    let run := fun flag => startExtendV2 (prog flag) .unreachable b f mem ⟨[]⟩ 1 cb
      args ⟨0, []⟩ 1
    let tree := fun flag => startExtendTb { bodyMeta := [] } (prog flag)
      b moved [] st 1 cb args [(dst, recv), (ty, src)]
      [.ptrTag (some 1), .seq [.none, .seq [.ptrTag (some 4)]]]
      ⟨0, []⟩ .unit 1 .unreachable
    run true = .fault .unsupported ∧ run false = .done (.aborted ⟨[]⟩) ∧
    tree true = .fault .unsupported ∧ overflowAborted (tree false) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A spliced child owns its optional key and needs its pointer tag.
The key must be released once together with the vector buffer. -/
private noncomputable def releaseChildren (s : StateTb) : Bool :=
  match tbDropVector s childRecord ⟨some 2, 0, .isize⟩ 1 1 (.ptrTag (some 2)) with
  | .ok done =>
    let dead := fun id => match findAllocation id done.mem.allocations with
      | some a => !a.live
      | none => false
    dead 2 && dead 3
  | _ => false

theorem refute_m2_child_drop :
    isBufferOwnerTb (.vec childRecord) = true ∧
    releaseChildren childState = true ∧
    releaseChildren { childState with memTags := [⟨1, 8, 2⟩] } = false :=
  ⟨rfl, rfl, rfl⟩

-- Reallocate a full child vector, then drop the two-element result.
-- A bound owned by the first element must survive relocation and be
-- released exactly once. The second child has no owned bound.
private noncomputable def relocateThenRelease (s : StateTb) : Bool :=
  let ptr := PtrVal.mk (some 1) 0 .isize
  let tag := TbTagVal.ptrTag (some 1)
  match execCoreCallTb { implicitWrites := false } 0 { isFreeze := true } s .vecPush
      [(.ref .mut (.vec childRecord), .ptr ptr), (childRecord, childValue none)]
      [tag, .seq [.seq [.none], .none, .none]] .unit with
  | (.ok .unit _, _, pushed) =>
    match tbReadVector pushed childRecord ptr tag 0 with
    | .ok (after, vec, bufTag) =>
      match tbDropVector after childRecord vec.ptr vec.cap vec.len bufTag with
      | .ok done =>
        let dead := fun id => match findAllocation id done.mem.allocations with
          | some a => !a.live
          | none => false
        Nat.beq vec.len.toNat 2 && dead 2 && dead 3 && dead 4
      | _ => false
    | _ => false
  | _ => false

theorem refute_m2_child_move :
    relocateThenRelease childState = true ∧
    relocateThenRelease { childState with memTags := [⟨1, 8, 2⟩] } = false :=
  by decide +kernel

-- The deferred-free queue stores page numbers. A replacement leaf
-- adds a separator vector after four bytes of padding. Use both
-- layouts from the pinned mutator.
private def pageNumber : MirTy :=
  .struct_ ⟨14, 12, 2, [0, 4, 8]⟩ [.int .i32 false, .int .i32 false, .int .i8 false]

private def numbered : Val :=
  .tuple [.scalar ⟨.i32, false, 4⟩, .scalar ⟨.i32, false, 9⟩, .scalar ⟨.i8, false, 1⟩]

private def replacement : MirTy :=
  .struct_ ⟨15, 40, 3, [0, 16]⟩ [pageNumber, .vec (.int .i8 false)]

private def withKey (id : Nat) : Val :=
  .tuple [numbered, .vec ⟨some id, 0, .isize⟩ 1 1]

private noncomputable def pageBuffer (full keyed : Bool) : StateTb :=
  let (ptr, n) := if full then (PtrVal.mk (some 2) 0 .isize, (1 : UInt64))
    else (danglingAligned (if keyed then 3 else 2), 0)
  let hdr : Allocation :=
    ⟨1, 3, .mut, encodeVecHandleV2 profileV2TargetEndian ptr n n, true⟩
  let raw := if keyed then encodeValV2 profileV2TargetEndian replacement (withKey 3)
    else encodeValV2 profileV2TargetEndian pageNumber numbered
  let bytes := match raw with | .ok bs => bs | _ => []
  let old : Allocation := ⟨2, if keyed then 3 else 2, .mut, bytes, true⟩
  let key : Allocation := ⟨3, 0, .mut, [.init 4 none], true⟩
  let fresh : Allocation := ⟨4, 0, .mut, [.init 8 none], true⟩
  let tb := miriInitAllocTree emptyTbState.tbState 1 1 24
  let tb := if full then miriInitAllocTree tb 2 2 bytes.length else tb
  let tags := if keyed then [MemPtrTag.mk 1 8 2, ⟨2, 24, 3⟩] else [⟨1, 8, 2⟩]
  { emptyTbState with
    nextTag := 5, tbState := miriInitAllocTree (miriInitAllocTree tb 3 3 1) 4 4 1
    memTags := if full then tags else []
    allocRootTags := (if full then [(2, 2)] else []) ++ [(1, 1), (3, 3), (4, 4)]
    mem := { allocations := (if full then [old] else []) ++ [hdr, key, fresh]
             nextAllocId := 5 } }

private noncomputable def pushPage (s : StateTb) (keyed : Bool) (source : Nat) :=
  let p := PtrVal.mk (some 1) 0 .isize
  let tag := TbTagVal.ptrTag (some 1)
  let numberTag := TbTagVal.seq [.none, .none, .none]
  let (ty, v, t) := if keyed then
    (replacement, withKey source, TbTagVal.seq [numberTag, .ptrTag (some source)])
    else (pageNumber, numbered, numberTag)
  execCoreCallTb { implicitWrites := true } 0 { isFreeze := true } s .vecPush
    [(.ref .mut (.vec ty), .ptr p), (ty, v)] [tag, t] .unit

-- Check the two key addresses through growth, then release both the
-- vector and its keys. Unrelated allocations must still be live.
private noncomputable def pushAndRelease (s : StateTb) (full keyed : Bool) : Bool :=
  let p := PtrVal.mk (some 1) 0 .isize
  let tag := TbTagVal.ptrTag (some 1)
  let ty := if keyed then replacement else pageNumber
  match pushPage s keyed 4 with
  | (.ok .unit _, _, pushed) =>
    match tbReadVector pushed ty p tag 0 with
    | .ok (after, vec, bufTag) =>
      let saved := fun off id =>
        match loadIndirectV2 after.mem ty ⟨5, off⟩ with
        | .ok (some (.tuple [_, .vec q 1 1])) =>
          q.allocId == some id && tbLookupMemTag 5 (off + 24) after.memTags == some id
        | _ => false
      let stored := if keyed then
        (if full then saved 0 3 && saved 40 4 else saved 0 4)
        else match loadIndirectV2 after.mem ty ⟨5, if full then 12 else 0⟩ with
          | .ok (some (.tuple [.scalar a, .scalar b, .scalar c])) =>
            a.bits.toNat == 4 && b.bits.toNat == 9 && c.bits.toNat == 1
          | _ => false
      match tbDropOwner after (.vec ty) vec.toVal bufTag with
      | .ok done =>
        let dead := fun id => match findAllocation id done.mem.allocations with
          | some a => !a.live
          | none => false
        stored && Nat.beq vec.len.toNat (if full then 2 else 1) && dead 5 &&
          (!full || dead 2) && dead 4 == keyed && dead 3 == (keyed && full) &&
          done.tbState.frames.isEmpty
      | _ => false
    | _ => false
  | _ => false

theorem refute_m2_replacement_keys :
    pushAndRelease (pageBuffer false false) false false = true ∧
    pushAndRelease (pageBuffer true false) true false = true ∧
    isBufferOwnerTb (.vec replacement) = true ∧
    isBufferRefTb .mut (.vec replacement) = true ∧
    pushAndRelease (pageBuffer false true) false true = true ∧
    pushAndRelease (pageBuffer true true) true true = true ∧
    (match (pushPage (pageBuffer true true) true 3).1 with
     | .fault .undefined => true
     | _ => false) = true ∧
    pushAndRelease { pageBuffer true true with memTags := [⟨1, 8, 2⟩] }
      true true = false :=
  by decide +kernel

/-- Return 1 from the second mapper with usize::MAX accumulated.
The original call has already moved the cursor. Its destination still
contains 17 and a separate page must be dropped on cleanup. -/
private noncomputable def mappedSumReturn (checked : Bool)
    (strategy : PanicStrategy) (edge : UnwindAction) :
    Program × StepResult StateTb (TerminalOut × StateTb) :=
  let word := MirTy.int .isize false
  let byte := MirTy.int .i8 false
  let env := MirTy.struct_ ⟨21, 0, 0, []⟩ []
  let cow := MirTy.adtEnum ⟨1, 24, 3, .isize, true, [0, 1], 0, .i64, false,
      18446744073709551615, 9223372036854775807, .niche 1 0 0 18446744073709551615⟩
    [.struct_ ⟨2, 24, 3, [8]⟩ [.ref .shared (.slice byte)],
     .struct_ ⟨3, 24, 3, [0]⟩ [.vec byte]]
  let ty := MirTy.struct_ ⟨4294967307, 24, 3, [0, 16, 24]⟩
    [.ref .shared (.slice cow), word, env]
  let cursor := Val.tuple
    [.slicePtr ⟨some 2, 0, .isize⟩ 2, usizeScalarVal 2, .tuple []]
  let caller : Body :=
    { argumentCount := 0, locals := [word, .vec byte, ty]
      basicBlocks := [
        { statements := [], terminator := .callVia .mappedSum 1
            [.move ⟨2, []⟩] ⟨0, []⟩ (some 1) edge },
        { statements := [], terminator := .return_ },
        { statements := [], terminator := .drop ⟨1, []⟩ 3 .terminate, cleanup := true },
        { statements := [], terminator := .unwindResume, cleanup := true }] }
  let mapper : Body :=
    { argumentCount := 2, locals := [word, .ref .mut env, .ref .shared cow]
      basicBlocks := [{ statements := [], terminator := .return_ }] }
  let p : Program :=
    { scope := .crate, pointerWidthBits := 64, mirProfileVersion := 3
      panicStrategy := strategy, hasLocalPanicHandler := false
      overflowChecks := checked, bodies := [caller, mapper] }
  let saved : FrameTb :=
    { frameId := 1
      frame := { defId := 0, blockIdx := 0, stmtIdx := 0
                 locals := [.immediate (some (usizeScalarVal 17)),
                            .immediate (some (.vec ⟨some 1, 0, .isize⟩ 2 1)),
                            .immediate none] }
      pending := some (.mapped ty cursor (.seq [.ptrTag (some 2), .none, .none])
        1 18446744073709551615)
      localTags := [.none, .ptrTag (some 1), .none] }
  let cb : FrameTb :=
    { frameId := 2
      frame := { defId := 1, blockIdx := 0, stmtIdx := 0
                 locals := [.immediate (some (usizeScalarVal 1)),
                            .immediate (some (.ptr ⟨none, 1, .isize⟩)),
                            .immediate (some (.ptr ⟨some 2, 24, .isize⟩))]
                 retDst? := some ⟨0, []⟩, retTarget? := some 1 }
      localTags := [.none, .none, .ptrTag (some 2)] }
  let bytes := match encodeValV2 profileV2TargetEndian cow
      (.adtVal 0 (.tuple [.slicePtr ⟨none, 1, .isize⟩ 0])) with
    | .ok bs => bs
    | .error _ => []
  let keys : Allocation :=
    { allocId := 2, alignLog2 := 3, mutability := .shared, bytes := bytes ++ bytes }
  let page : Allocation :=
    { allocId := 1, alignLog2 := 0, mutability := .mut, bytes := [.init 7 none, .uninit] }
  let st : StateTb :=
    { frames := [cb, saved], nextFrameId := 3, nextTag := 3
      mem := { nextAllocId := 3, allocations := [page, keys] }, callerMem := ⟨[keys]⟩
      allocRootTags := [(1, 1), (2, 2)], memTags := []
      tbState := miriInitAllocTree (miriInitAllocTree
        { frames := [⟨2, []⟩, ⟨1, []⟩], allocTrees := [] } 1 1 2) 2 2 48 }
  (p, evalStepTbWithState p ⟨[]⟩ 0 st)

/-- A checked overflow that aborts must discard the returned mapper
and leave no pending operation on the suspended caller. -/
private noncomputable def mappedSumAborts (strategy : PanicStrategy)
    (edge : UnwindAction) : Bool :=
  match (mappedSumReturn true strategy edge).2 with
  | .done (.aborted _, st) =>
    match st.frames, st.tbState.frames with
    | [f], [⟨1, []⟩] =>
      match f.frameId, f.pending, f.frame.locals with
      | 1, none, .immediate (some (.scalar x)) :: _ => x.bits.toNat == 17
      | _, _, _ => false
    | _, _ => false
  | _ => false

/-- Unchecked addition wraps and stores zero. Checked addition jumps
to cleanup without writing the sum. Only the explicit drop retires the
page, consumes the handle and clears its tag before unwind resumes.
Check both ways that overflow can abort in the caller as well. -/
theorem refute_page_builder_sum :
    (match (mappedSumReturn false .unwind (.cleanup 2)).2 with
     | .step s =>
       match s.frames with
       | [f] =>
         match f.frame.blockIdx, f.pending, f.frame.locals with
         | 1, none, .immediate (some (.scalar x)) :: _ => x.bits.toNat == 0
         | _, _, _ => false
       | _ => false
     | _ => false) = true ∧
    (match mappedSumReturn true .unwind (.cleanup 2) with
     | (p, .step s) =>
       match s.frames, s.mem.allocations.map Allocation.live with
       | [f], [true, true] =>
         match f.frame.blockIdx, f.pending, f.frame.locals with
         | 2, none, .immediate (some (.scalar x)) :: _ =>
           match evalStepTbWith p ⟨[]⟩ 0 s with
           | .step after =>
             match after.frames, after.mem.allocations.map Allocation.live with
             | [g], [false, true] =>
               match g.frame.locals, g.localTags, evalStepTbWith p ⟨[]⟩ 0 after with
               | [_, .immediate none, _], [_, .none, _], .done (.unwound _) =>
                 x.bits.toNat == 17
               | _, _, _ => false
             | _, _ => false
           | _ => false
         | _, _, _ => false
       | _, _ => false
     | _ => false) = true ∧
    mappedSumAborts .abort .unreachable = true ∧
    mappedSumAborts .unwind .terminate = true :=
  by decide +kernel

private def emptyOwner (id : Nat) : Val := .vec ⟨some id, 0, .isize⟩ 0 0

private def emptyOwnerMem : CallerMemory :=
  ⟨[1, 2].map (fun id =>
    { allocId := id, alignLog2 := 3, mutability := .mut, bytes := [], live := true })⟩

/-- At entry, ownership is independent of the length of both spans. -/
theorem refute_page_builder_entry_owners :
    let body : Body :=
      { argumentCount := 2, locals := [.unit, pairVecTy, pairVecTy]
        basicBlocks := [{ statements := [], terminator := .return_ }] }
    let run := fun id =>
      initStateTbWith (dummyTbProg body) { bodyMeta := [] }
        { args := [emptyOwner 1, emptyOwner id], callerMem := emptyOwnerMem }
    run 1 = .error .undefined ∧
    (match run 2 with | .ok _ => true | _ => false) = true :=
  ⟨rfl, rfl⟩

/-- Returning two empty mixed buffers in one value requires the same
distinct ownership as passing them in separate arguments. -/
theorem refute_page_builder_return_owners :
    let result := MirTy.struct_ ⟨12, 48, 3, [0, 24]⟩ [pairVecTy, pairVecTy]
    let body : Body :=
      { argumentCount := 0, locals := [result]
        basicBlocks := [{ statements := [], terminator := .return_ }] }
    let run := fun id =>
      let v := Val.tuple [emptyOwner 1, emptyOwner id]
      let f : FrameTb :=
        { frameId := 1
          frame := { defId := 0, blockIdx := 0, stmtIdx := 0
                     locals := [.immediate (some v)] }
          localTags := [.seq [.ptrTag (some 1), .ptrTag (some id)]] }
      let mem := entryMemoryWithCaller emptyOwnerMem
      let st := tbRegisterMissingAllocs
        { emptyTbState with
          frames := [f], nextFrameId := 2
          tbState := { frames := [{ frameId := 1, protectedTags := [] }],
                       allocTrees := [] }
          callerMem := emptyOwnerMem, mem := mem } mem.allocations
      evalTerminatorTb (dummyTbProg body) { localFacts := [] } body
        { statements := [], terminator := .return_ } f [] st .unwind false false
    run 1 = .fault .undefined ∧
    (match run 2 with | .done (.returned _, _) => true | _ => false) = true :=
  ⟨rfl, rfl⟩

private def sliceLenIndirectDstBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_core_call_indirect_dst"
    locals := [.int .isize false, .ref .shared (.slice (.int .i8 false))]
    basicBlocks := [{
      statements := []
      terminator :=
        .coreCall .sliceLen [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
    }] }

private def sliceLenIndirectFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.indirect ⟨1, 0⟩, .immediate none]
    }
    localTags := [.none, .none] }

/-- Guard `tb_core_call_rejects_indirect_dst`: `evalTerminatorTb` `.coreCall`
fails closed `.fault .unsupported` when `dst` is an `.indirect` stack slot
(even for ops admitted by `coreCallOperandsAdmittedV2` such as `.sliceLen`). -/
theorem refute_tb_core_call_rejects_indirect_dst :
    evalTerminatorTb (dummyTbProg sliceLenIndirectDstBody) { localFacts := [] }
        sliceLenIndirectDstBody
        { statements := []
          terminator :=
            .coreCall .sliceLen [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ }
        sliceLenIndirectFrame [] emptyTbState .unwind false false =
      .fault .unsupported :=
  rfl

private def sysrootInPlaceBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_sysroot_inplace_arg"
    locals := [.int .i8 false, .int .i8 false, .int .i8 false]
    basicBlocks := [{
      statements := []
      terminator :=
        .sysrootCall { kind := .wrappingAdd, width := .i8, signed := false }
          [.move ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_
    }] }

private def sysrootInPlaceFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .indirect ⟨1, 0⟩, .immediate none]
    }
    localTags := [.none, .none, .none] }

/-- Guard `tb_sysroot_call_rejects_inplace_args`: `evalTerminatorTb`
`.sysrootCall` fails closed `.fault .unsupported` when an argument moves an
`.indirect` local (`callInPlaceArgsV2`). -/
theorem refute_tb_sysroot_call_rejects_inplace_args :
    evalTerminatorTb (dummyTbProg sysrootInPlaceBody) { localFacts := [] }
        sysrootInPlaceBody
        { statements := []
          terminator :=
            .sysrootCall { kind := .wrappingAdd, width := .i8, signed := false }
              [.move ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ }
        sysrootInPlaceFrame [] emptyTbState .unwind false false =
      .fault .unsupported :=
  rfl

/-- A function with a local of type `owner` and a raw pointer. -/
private def tbExecRawMixBody (owner : MirTy) : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_exec_raw_mix"
    locals := [.unit, owner, .rawPtr .mut (.int .i64 false)]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def tbExecRawMixProg (owner : MirTy) : Program :=
  { scope := .unit
    bodies := [tbExecRawMixBody owner]
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 3 }

/-- Guard `tb_init_state_rejects_box_raw_ptr_mix`: `initStateTbWith` fails
closed `.error .unsupported` when the entry body mixes a `Box` local with a raw
pointer local. It admits a `Vec` in place of the `Box`. -/
theorem refute_tb_init_state_rejects_box_raw_ptr_mix :
    let start (owner : MirTy) : Option FaultKind :=
      match initStateTbWith (tbExecRawMixProg owner) { bodyMeta := [] }
          { args := [], callerMem := ⟨[]⟩ } with
      | .ok _ => none
      | .error k => some k
    start (.box (.int .i8 false)) = some .unsupported ∧
      start (.vec (.int .i8 false)) = none :=
  ⟨rfl, rfl⟩

/-- Guard `tb_call_rejects_box_raw_ptr_mix`: `bodyCallAdmittedTb` rejects a
callee mixing a `Box` local with a raw pointer local. It admits a `Vec` in place
of the `Box`. -/
theorem refute_tb_call_rejects_box_raw_ptr_mix :
    bodyCallAdmittedTb (tbExecRawMixBody (.box (.int .i8 false))) = false ∧
      bodyCallAdmittedTb (tbExecRawMixBody (.vec (.int .i8 false))) = true :=
  ⟨rfl, rfl⟩

private def tbCallerBoxBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_caller_box"
    locals := [.unit, .box (.int .i8 false)]
    basicBlocks := [{
      statements := []
      terminator := .call 1 [] ⟨0, []⟩ (some 0) .continue_
    }] }

private def tbCalleeRawBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_callee_raw"
    locals := [.unit, .rawPtr .mut (.int .i64 false)]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def tbCrossBoxRawProg : Program :=
  { scope := .unit
    bodies := [tbCallerBoxBody, tbCalleeRawBody]
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 3 }

private def tbCallerBoxFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate none]
    }
    localTags := [.none, .none] }

/-- Guard `tb_call_rejects_caller_box_callee_raw`: `evalCallTb` fails closed
`.fault .unsupported` when an active caller frame reaches a `Box` and the callee
uses a raw pointer. -/
theorem refute_tb_call_rejects_caller_box_callee_raw :
    evalCallTb { bodyMeta := [] } tbCrossBoxRawProg tbCallerBoxBody
        tbCallerBoxFrame [] emptyTbState 1 [] ⟨0, []⟩ (some 0) .continue_ =
      .fault .unsupported :=
  rfl

private def tbDynU32Ty : MirTy := .int .i32 false

private def tbDynSmallStruct : MirTy :=
  .struct_ { id := 1, size := 4, alignLog2 := 2, fieldOffsets := [0] } [tbDynU32Ty]

private def tbDynMutCallee : Body :=
  { argumentCount := 1
    isUnsafe := false
    identity := "guard::tb_dyn_mut_callee"
    locals := [tbDynU32Ty, .ref .mut tbDynSmallStruct]
    basicBlocks := [{
      statements := [.assign ⟨0, []⟩ (.use (.constant ⟨tbDynU32Ty, .scalar 1⟩))]
      terminator := .return_
    }] }

private def tbDynVt : VTableDesc :=
  { traitId := 0
    concreteTy := tbDynSmallStruct
    size := 4
    alignLog2 := 2
    methods := [{ slotIdx := 0, callee := 0, requiresMut := true }] }

private def tbDynSharedCaller : Body :=
  { argumentCount := 1
    isUnsafe := false
    identity := "guard::tb_dyn_shared_caller"
    locals := [tbDynU32Ty, .ref .shared (.dynTrait 0)]
    basicBlocks := [{
      statements := []
      terminator := .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
    }]
    vtables := [tbDynVt] }

private def tbDynSmallAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 2
    mutability := .mut
    bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none]
    live := true }

/-- Guard `tb_dyn_retag_srw_not_frozen`: `tbDynRetagFacts` maps
`RetagPermV2.sharedReadWrite` (`&dyn Trait`) to `isFreeze = false` (`.cell`),
not `isFreeze = true` (`.frozen`). -/
theorem refute_tb_dyn_retag_srw_not_frozen :
    (tbDynRetagFacts .shared (.dynTrait 0) { isFreeze := true }).isFreeze = false :=
  rfl

/-- Guard `tb_init_state_rejects_incoherent_vtables`: `initStateTbWith` fails
closed `.error .unsupported` when `body.vtables` disagrees with `p.vtables`. -/
theorem refute_tb_init_state_rejects_incoherent_vtables :
    let prog : Program := {
      scope := .unit
      bodies := [tbDynMutCallee, { tbDynSharedCaller with vtables := [] }]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 3
      vtables := [tbDynVt]
    }
    initStateTbWith prog { bodyMeta := [] }
        { args := [.dynPtr ⟨some 1, 0, .isize⟩ 0], callerMem := ⟨[tbDynSmallAlloc]⟩ } =
      .error .unsupported :=
  rfl

/-- Guard `tb_vtable_call_rejects_shared_mut_slot`: `evalVtableCallTb` fails
closed `.fault .undefined` when calling a `requiresMut = true` slot through a
shared `&dyn Trait` receiver. -/
theorem refute_tb_vtable_call_rejects_shared_mut_slot :
    let prog : Program := {
      scope := .unit
      bodies := [{ tbDynMutCallee with vtables := [tbDynVt] }, tbDynSharedCaller]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 3
      vtables := [tbDynVt]
    }
    let st : StateTb := {
      frames := []
      nextFrameId := 2
      nextTag := 2
      tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
      memTags := []
      allocRootTags := [(1, 1)]
      callerMem := ⟨[tbDynSmallAlloc]⟩
      mem := { allocations := [tbDynSmallAlloc], nextAllocId := 2 }
    }
    let fr : FrameTb := {
      frameId := 1
      frame := {
        defId := 1, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none, .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0))]
      }
      localTags := [.none, .ptrTag (some 1)]
    }
    evalVtableCallTb { bodyMeta := [] } prog tbDynSharedCaller fr [] st
        0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined :=
  rfl

/-- Guard `tb_vtable_call_protects_self`: `evalVtableCallTb` retags the
unpacked concrete receiver under `calleeFid` (`tbRetagParamsLoop`), allocating
a fresh protected child tag (`nextTag` advances from 2 to 3). -/
theorem refute_tb_vtable_call_protects_self :
    let mutCaller : Body := {
      argumentCount := 1
      isUnsafe := false
      identity := "guard::tb_dyn_mut_caller"
      locals := [tbDynU32Ty, .ref .mut (.dynTrait 0)]
      basicBlocks := [{
        statements := []
        terminator := .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
      }]
      vtables := [tbDynVt]
    }
    let prog : Program := {
      scope := .unit
      bodies := [{ tbDynMutCallee with vtables := [tbDynVt] }, mutCaller]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 3
      vtables := [tbDynVt]
    }
    let st : StateTb := {
      frames := []
      nextFrameId := 2
      nextTag := 2
      tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
      memTags := []
      allocRootTags := [(1, 1)]
      callerMem := ⟨[tbDynSmallAlloc]⟩
      mem := { allocations := [tbDynSmallAlloc], nextAllocId := 2 }
    }
    let fr : FrameTb := {
      frameId := 1
      frame := {
        defId := 1, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none, .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0))]
      }
      localTags := [.none, .ptrTag (some 1)]
    }
    match evalVtableCallTb { bodyMeta := [] } prog mutCaller fr [] st
        0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ with
    | .step st' => st'.nextTag = 3
    | _ => False :=
  rfl

private def callFault {out : Type} : StepResult StateTb out → Option FaultKind
  | .step _ => none
  | .fault k => some k
  | .done _ => some .undefined

/-- The fault of each kind of call from a function with a local of type
`callerTy` to one with a local of type `calleeTy`: of a function, of a method of
a trait object, and of a function pointer. `none` if the call starts. -/
private noncomputable def callFaults (callerTy calleeTy : MirTy) :
    List (Option FaultKind) :=
  let selfTy : MirTy := .ref .shared tbDynSmallStruct
  let vt : VTableDesc := { tbDynVt with
    methods := [{ slotIdx := 0, callee := 0, requiresMut := false }] }
  let body (args : Nat) (locals : List MirTy) : Body :=
    { argumentCount := args, locals, identity := "guard::tb_call_kinds"
      basicBlocks := [{ statements := [], terminator := .return_ }]
      vtables := [vt] }
  let caller :=
    body 0 [.unit, selfTy, .ref .shared (.dynTrait 0), .fnPtr 1, callerTy]
  let p : Program :=
    { bodies := [body 1 [.unit, selfTy, calleeTy], caller]
      entryDefId := 1, pointerWidthBits := 64, mirProfileVersion := 3
      scope := .crate, vtables := [vt] }
  let st : StateTb :=
    { frames := [], nextFrameId := 2, nextTag := 2
      tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
      memTags := [], allocRootTags := [(1, 1)]
      callerMem := ⟨[tbDynSmallAlloc]⟩
      mem := { allocations := [tbDynSmallAlloc], nextAllocId := 2 } }
  let f : FrameTb :=
    { frameId := 1
      frame := {
        defId := 1, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
          .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0)),
          .immediate (some (.ptr ⟨some 0, 1, .isize⟩)), .immediate none] }
      localTags := [.none, .ptrTag (some 1), .ptrTag (some 1), .none, .none] }
  let facts : TbProgramMeta := { bodyMeta := [] }
  [callFault (evalCallTb facts p caller f [] st 0 [.copy ⟨1, []⟩] ⟨0, []⟩
      (some 0) .continue_),
    callFault (evalVtableCallTb facts p caller f [] st 0 0 [.copy ⟨2, []⟩]
      ⟨0, []⟩ (some 0) .continue_),
    callFault (evalCallIndirectTb facts p caller f [] st .rust
      (.copy ⟨3, []⟩) [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_)]

/-- Guards `tb_call_rejects_caller_raw_callee_box`,
`tb_vtable_call_rejects_caller_box`, `tb_vtable_call_rejects_callee_box`,
`tb_call_indirect_rejects_caller_box`, and
`tb_call_indirect_rejects_callee_box`: no kind of call brings a `Box` and raw
pointers together, whichever of the two functions has the `Box`. A `Vec` may be
in either. -/
theorem refute_tb_calls_keep_boxes_apart :
    let raw : MirTy := .rawPtr .mut (.int .i64 false)
    let refused := List.replicate 3 (some FaultKind.unsupported)
    callFaults (.box (.int .i8 false)) raw = refused ∧
      callFaults raw (.box (.int .i8 false)) = refused ∧
      callFaults (.vec (.int .i8 false)) raw = [none, none, none] ∧
      callFaults raw (.vec (.int .i8 false)) = [none, none, none] :=
  ⟨rfl, rfl, rfl, rfl⟩

private def tbUnsafeCellU32Ty : MirTy :=
  .struct_ { id := 9901, size := 4, alignLog2 := 2, fieldOffsets := [0] }
    [.int .i32 false]

/-- Guard `tb_core_recv_facts_rejects_projected_ref`: `tbCoreRecvFacts` fails
closed `.error .unsupported` when a `.ref` receiver is projected and
`tmeta.localFacts` is non-empty. -/
theorem refute_tb_core_recv_facts_rejects_projected_ref :
    tbCoreRecvFacts { localFacts := [(1, { isFreeze := false })] }
        [.copy ⟨1, [.field 0 (.ref .shared tbUnsafeCellU32Ty)]⟩]
        [(.ref .shared tbUnsafeCellU32Ty, .ptr ⟨some 1, 0, .isize⟩)] =
      .error .unsupported :=
  rfl

/-- Guards `tb_call_indirect_forged_scalar_ub`,
`tb_call_indirect_protects_params`, `tb_call_indirect_abi_mismatch_ub`,
`tb_call_indirect_unwinding_call_abi`, and
`tb_body_call_admitted_rejects_unwinding_abi`: `evalCallIndirectTb` faults
`.undefined` on a forged integer fn pointer and on Rust <-> C ABI mismatches,
fails closed `.unsupported` on unwinding call-site ABIs (even on forged
scalars) and on unwinding callee bodies in `bodyCallAdmittedTb`, and retags
reference parameters under the fresh callee `FnEntry` protector (advancing
`nextTag` from `2` to `3`) for both `.rust` and matching `.c false` indirect
calls. -/
theorem refute_tb_call_indirect_guards :
    let u32Ty : MirTy := .int .i32 false
    let refMutU32 : MirTy := .ref .mut u32Ty
    let callee : Body := {
      argumentCount := 1
      locals := [u32Ty, refMutU32]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::tb_indirect_callee"
    }
    let cCallee : Body := { callee with
      identity := "guard_mutation::tb_indirect_callee_c"
      abi := .c false
    }
    let cUnwindCallee : Body := { callee with
      identity := "guard_mutation::tb_indirect_callee_c_unwind"
      abi := .c true
    }
    let sysUnwindCallee : Body := { callee with
      identity := "guard_mutation::tb_indirect_callee_sys_unwind"
      abi := .system true
    }
    let caller : Body := {
      argumentCount := 2
      locals := [u32Ty, .fnPtr 1, refMutU32]
      basicBlocks := [{
        statements := []
        terminator :=
          .callIndirect .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_
      }]
      identity := "guard_mutation::tb_indirect_caller"
    }
    let prog : Program := {
      bodies := [callee, cCallee, caller]
      entryDefId := 2
      pointerWidthBits := 64
      mirProfileVersion := 3
      scope := .crate
    }
    let st : StateTb := {
      frames := []
      nextFrameId := 2
      nextTag := 2
      tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
      memTags := []
      allocRootTags := [(1, 1)]
      callerMem := ⟨[tbDynSmallAlloc]⟩
      mem := { allocations := [tbDynSmallAlloc], nextAllocId := 2 }
    }
    let frForged : FrameTb := {
      frameId := 1
      frame := {
        defId := 2, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none,
                   .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 0x1000⟩)),
                   .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
      }
      localTags := [.none, .none, .ptrTag (some 1)]
    }
    let frOk : FrameTb := {
      frameId := 1
      frame := {
        defId := 2, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none,
                   .immediate (some (.ptr ⟨some 0, UInt64.ofNat 1, .isize⟩)),
                   .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
      }
      localTags := [.none, .none, .ptrTag (some 1)]
    }
    let frC : FrameTb := {
      frameId := 1
      frame := {
        defId := 2, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none,
                   .immediate (some (.ptr ⟨some 0, UInt64.ofNat 2, .isize⟩)),
                   .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
      }
      localTags := [.none, .none, .ptrTag (some 1)]
    }
    evalCallIndirectTb { bodyMeta := [] } prog caller frForged [] st
      .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined ∧
    evalCallIndirectTb { bodyMeta := [] } prog caller frForged [] st
      (.c true) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .unsupported ∧
    evalCallIndirectTb { bodyMeta := [] } prog caller frC [] st
      .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined ∧
    evalCallIndirectTb { bodyMeta := [] } prog caller frOk [] st
      (.c false) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined ∧
    (match evalCallIndirectTb { bodyMeta := [] } prog caller frOk [] st
        .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ with
     | .step st' => st'.nextTag = 3
     | _ => False) ∧
    (match evalCallIndirectTb { bodyMeta := [] } prog caller frC [] st
        (.c false) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ with
     | .step st' => st'.nextTag = 3
     | _ => False) ∧
    bodyCallAdmittedTb cUnwindCallee = false ∧
    bodyCallAdmittedTb sysUnwindCallee = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `struct RefPair { r: &mut i64, x: i64 }`. -/
private def nestedRefPairTy : MirTy :=
  .struct_ { id := 9910, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }
    [.ref .mut (.int .i64 false), .int .i64 false]

/-- Allocation `2` holds a `RefPair` whose `r` points into allocation `3`,
which does not exist. -/
private def danglingNestedRefMem : MemoryState :=
  { nextAllocId := 3
    allocations := [{
      allocId := 2
      alignLog2 := 3
      mutability := .mut
      bytes := List.replicate 8 (AllocByte.init 0 (some 3)) ++
        List.replicate 8 (AllocByte.init 0 none)
      live := true }] }

/-- Guard `tb_entry_refs_follow_nested_refs`: an entry `&mut RefPair` whose
stored reference dangles is not valid, because entry validity follows
references behind references (`tbEntryNestedRefsValid`). -/
theorem refute_tb_entry_refs_follow_nested_refs :
    entryRefsValidTb {} danglingNestedRefMem 1 [.ref .mut nestedRefPairTy]
      [.ptr ⟨some 2, 0, .isize⟩] = false :=
  rfl

/-- Guard `tb_struct_field_refuses_ref_to_pointer`: a Tree Borrows struct
field may not be a reference to a reference or to a raw pointer. -/
theorem refute_tb_struct_field_refuses_ref_to_pointer :
    isSupportedTbStructFieldTy (.ref .mut (.ref .mut (.int .i64 false))) = false ∧
    isSupportedTbStructFieldTy (.ref .shared (.rawPtr .mut (.int .i64 false))) = false :=
  ⟨rfl, rfl⟩

/-- The cursor is either just about to move into sum, or suspended
with a given running total and a mapper returning 1. Allocation 1 is
the referent, 2 the index slice, and 3 the private mapper slot. -/
private noncomputable def indexDispatch (length : UInt64) (resume : Option Nat) :
    StepResult StateTb (TerminalOut × StateTb) :=
  let word := MirTy.int .isize false
  let value := MirTy.struct_ ⟨22, 8, 3, [0]⟩ [word]
  let env := MirTy.struct_ ⟨21, 8, 3, [0]⟩ [.ref .shared value]
  let ty := MirTy.struct_ ⟨4294967307, 24, 3, [0, 16]⟩
    [.ref .shared (.slice word), env]
  let cursor := Val.tuple
    [.slicePtr ⟨some 2, 0, .isize⟩ length, .tuple [.ptr ⟨some 1, 0, .isize⟩]]
  let caller : Body :=
    { argumentCount := 0, locals := [word, ty]
      basicBlocks := [
        { statements := [], terminator := .callVia .mappedSum 1
            [.move ⟨1, []⟩] ⟨0, []⟩ (some 1) .unreachable },
        { statements := [], terminator := .return_ }] }
  let mapper : Body :=
    { argumentCount := 2, locals := [word, .ref .mut env, .ref .shared word]
      basicBlocks := [{ statements := [], terminator := .return_ }] }
  let p : Program :=
    { scope := .crate, pointerWidthBits := 64, mirProfileVersion := 3
      panicStrategy := .abort, hasLocalPanicHandler := false
      overflowChecks := true, bodies := [caller, mapper] }
  let saved : FrameTb :=
    { frameId := 1
      frame := { defId := 0, blockIdx := 0, stmtIdx := 0
                 locals := [.immediate (some (usizeScalarVal 17)), .immediate (some cursor)] }
      localTags := [.none, .seq [.ptrTag (some 2), .seq [.ptrTag (some 1)]]] }
  let bytes := match encodeValV2 profileV2TargetEndian word (usizeScalarVal 1) with
    | .ok bs => bs
    | .error _ => []
  let keys : Allocation :=
    { allocId := 2, alignLog2 := 3, mutability := .shared, bytes := bytes ++ bytes }
  let page : Allocation :=
    { allocId := 1, alignLog2 := 3, mutability := .shared, bytes := bytes }
  let st : StateTb :=
    { frames := [saved], nextFrameId := 2, nextTag := 3
      mem := { nextAllocId := 3, allocations := [page, keys] }, callerMem := ⟨[page, keys]⟩
      allocRootTags := [(1, 1), (2, 2)], memTags := []
      tbState := miriInitAllocTree (miriInitAllocTree
        { frames := [⟨1, []⟩], allocTrees := [] } 1 1 8) 2 2 16 }
  match resume with
  | none => evalStepTbWithState p ⟨[]⟩ 0 st
  | some acc =>
    let pending := IteratorFoldTb.borrowedMap ty cursor
      (.seq [.ptrTag (some 2), .seq [.ptrTag (some 1)]]) ⟨3, 0⟩ 0 acc
    let waiting : FrameTb :=
      { saved with
        frame := { saved.frame with
          locals := [.immediate (some (usizeScalarVal 17)), .immediate none] }
        pending := some pending, localTags := [.none, .none] }
    let cb : FrameTb :=
      { frameId := 2
        frame := { defId := 1, blockIdx := 0, stmtIdx := 0
                   locals := [.immediate (some (usizeScalarVal 1)),
                              .immediate (some (.ptr ⟨some 3, 0, .isize⟩)),
                              .immediate (some (.ptr ⟨some 2, 0, .isize⟩))]
                   retDst? := some ⟨0, []⟩, retTarget? := some 1 }
        localTags := [.none, .ptrTag (some 3), .ptrTag (some 2)] }
    let payload := match encodeValV2 profileV2TargetEndian (.ref .shared value)
        (.ptr ⟨some 1, 0, .isize⟩) with
      | .ok bs => bs
      | .error _ => []
    let slot : Allocation :=
      { allocId := 3, alignLog2 := 3, mutability := .mut, bytes := payload }
    let tb := { st.tbState with frames := [⟨2, []⟩, ⟨1, []⟩] }
    evalStepTbWithState p ⟨[]⟩ 0
      { st with
        frames := [cb, waiting], nextFrameId := 3, nextTag := 4
        mem := { nextAllocId := 4, allocations := [page, keys, slot] }
        allocRootTags := (3, 3) :: st.allocRootTags, memTags := [⟨3, 0, 1⟩]
        tbState := miriInitAllocTree tb 3 3 8 }

private noncomputable def indexVisit (resume : Option Nat) (i acc : Nat) : Bool :=
  match indexDispatch 2 resume with
  | .step s =>
    match s.frames, s.memTags with
    | [cb, f], [⟨3, 0, 1⟩] =>
      match cb.frame.locals, f.pending with
      | [.immediate none, .immediate (some (.ptr ⟨some 3, 0, _⟩)),
          .immediate (some (.ptr ⟨some 2, off, _⟩))],
          some (.borrowedMap _ _ _ ⟨3, 0⟩ j total) =>
        Nat.beq j i && Nat.beq off.toNat (i * 8) && Nat.beq total acc
      | _, _ => false
    | _, _ => false
  | _ => false

private noncomputable def indexResult (length : UInt64) (resume : Option Nat)
    (expected : Nat) : Bool :=
  match indexDispatch length resume with
  | .step s =>
    match s.frames, s.memTags, s.mem.allocations.map Allocation.live with
    | [f], [], [true, true, false] =>
      match f.frame.locals, f.frame.blockIdx, f.pending with
      | [.immediate (some (.scalar n)), .immediate none], 1, none =>
        Nat.beq n.bits.toNat expected
      | _, _, _ => false
    | _, _, _ => false
  | _ => false

/-- Check the first and second calls, both empty and nonempty completion,
and that overflow retires the slot and preserves the destination. -/
theorem refute_index_map :
    indexVisit none 0 0 = true ∧ indexVisit (some 0) 1 1 = true ∧
    indexResult 0 none 0 = true ∧ indexResult 1 (some 0) 1 = true ∧
    (match indexDispatch 1 (some 18446744073709551615) with
     | .done (.aborted _, s) =>
       match s.frames, s.memTags, s.mem.allocations.map Allocation.live with
       | [f], [], [true, true, false] =>
         match f.pending, f.frame.locals with
         | none, [.immediate (some (.scalar n)), .immediate none] => Nat.beq n.bits.toNat 17
         | _, _ => false
       | _, _, _ => false
     | _ => false) = true :=
  by decide +kernel


/-- Start a real count call on two initialized slices. For a callback
return test, fill its result slot with the given bit. An unwind uses
the callback's cleanup block instead. -/
private noncomputable def prefixRun (n m : UInt64) (resume : Option Bool)
    (unwind : Bool := false) : StepResult StateTb (TerminalOut × StateTb) :=
  let word := MirTy.int .isize false
  let byte := MirTy.int .i8 false
  let view := MirTy.ref .shared (.slice byte)
  let env := MirTy.struct_ ⟨21, 0, 0, []⟩ []
  let pair := MirTy.struct_ ⟨22, 16, 3, [8, 0]⟩ [.ref .shared byte, .ref .shared byte]
  let ty := MirTy.struct_ ⟨4294967307, 56, 3, [0, 16, 32]⟩ [view, view, env]
  let cursor := Val.tuple
    [.slicePtr ⟨some 1, 0, .isize⟩ n, .slicePtr ⟨some 2, 1, .isize⟩ m, .tuple []]
  let caller : Body :=
    { argumentCount := 0, locals := [word, ty]
      basicBlocks := [
        { statements := [], terminator := .callVia .prefixCount 1
            [.move ⟨1, []⟩] ⟨0, []⟩ (some 1) (.cleanup 2) },
        { statements := [], terminator := .return_ },
        { statements := [], terminator := .unwindResume, cleanup := true }] }
  let predicate : Body :=
    { argumentCount := 2, locals := [.bool, .ref .mut env, .ref .shared pair]
      basicBlocks := [
        { statements := [], terminator := .return_ },
        { statements := [], terminator := .unwindResume, cleanup := true }] }
  let p : Program :=
    { scope := .crate, pointerWidthBits := 64, mirProfileVersion := 3
      panicStrategy := .unwind, hasLocalPanicHandler := false
      overflowChecks := true, bodies := [caller, predicate] }
  let saved : FrameTb :=
    { frameId := 1
      frame := { defId := 0, blockIdx := 0, stmtIdx := 0
                 locals := [.immediate (some (usizeScalarVal 17)), .immediate (some cursor)] }
      localTags := [.none, .seq [.ptrTag (some 1), .ptrTag (some 2), .none]] }
  let a : Allocation :=
    { allocId := 1, alignLog2 := 0, mutability := .shared, bytes := [.init 1 none, .init 2 none] }
  let b : Allocation :=
    { allocId := 2, alignLog2 := 0, mutability := .shared
      bytes := [.uninit, .init 1 none, .init 3 none] }
  let st : StateTb :=
    { frames := [saved], nextFrameId := 2, nextTag := 3
      mem := { nextAllocId := 3, allocations := [a, b] }, callerMem := ⟨[a, b]⟩
      allocRootTags := [(1, 1), (2, 2)], memTags := []
      tbState := miriInitAllocTree (miriInitAllocTree
        { frames := [⟨1, []⟩], allocTrees := [] } 1 1 2) 2 2 3 }
  let step := evalStepTbWithState p ⟨[]⟩ 0
  match resume, step st with
  | some keep, .step s =>
    match s.frames with
    | [cb, f] =>
      let frame := { cb.frame with
                      blockIdx := if unwind then 1 else 0
                      locals := .immediate (some (.bool keep)) :: cb.frame.locals.drop 1 }
      step { s with frames := [{ cb with frame := frame }, f] }
    | _ => .fault .unsupported
  | _, out => out

/-- The field layout here is reversed. Each byte reference must carry
its own stored provenance, including on resumption at index 1. -/
private noncomputable def prefixVisit (resume : Option Bool) (i : Nat) : Bool :=
  match prefixRun 2 2 resume with
  | .step s =>
    match s.frames with
    | [cb, f] =>
      match cb.frame.locals, f.pending with
      | [_, _, .immediate (some (.ptr ⟨some id, 0, _⟩))],
          some (.zipPrefix _ _ _ j mp) =>
        match findAllocation id s.mem.allocations with
        | some a =>
          let get := fun off aid pos =>
            match decodeValV2 profileV2TargetEndian (.ref .shared (.int .i8 false))
                ((a.bytes.drop off).take 8), tbLookupMemTag id off s.memTags with
            | .ok (some (.ptr ⟨some k, b, _⟩)), some tag =>
              Nat.beq k aid && Nat.beq b.toNat pos &&
                match tbAccessMem s (some aid) (some tag) pos 1 .read with
                | .ok _ => true
                | _ => false
            | _, _ => false
          Nat.beq id mp.allocId && Nat.beq i j && get 8 1 i && get 0 2 (i + 1)
        | none => false
      | _, _ => false
    | _ => false
  | _ => false

private noncomputable def prefixDone (n m : UInt64) (resume : Option Bool)
    (expected : Nat) (unwind : Bool := false) : Bool :=
  match prefixRun n m resume unwind with
  | .step s =>
    match s.frames, s.memTags, s.tbState.frames with
    | [f], [], [⟨1, []⟩] =>
      match f.frame.locals, f.pending with
      | [.immediate (some (.scalar count)), .immediate none], none =>
        Nat.beq f.frame.blockIdx (if unwind then 2 else 1) &&
        Nat.beq count.bits.toNat expected &&
          match s.mem.allocations.map Allocation.live, resume with
          | [true, true], none | [true, true, false], some _ => true
          | _, _ => false
      | _, _ => false
    | _, _, _ => false
  | _ => false

/-- Count only successful calls and stop before the shorter slice ends.
On false or unwinding the next call must never be made. In the latter
case the count's destination remains untouched. -/
theorem refute_zip_prefix :
    prefixDone 0 2 none 0 = true ∧ prefixVisit none 0 = true ∧
    prefixVisit (some true) 1 = true ∧ prefixDone 2 1 (some true) 1 = true ∧
    prefixDone 2 2 (some false) 0 = true ∧ prefixDone 2 2 (some true) 17 true = true :=
  by decide +kernel

/-- A `#[repr(C)]` struct with a `u32` and a `p`, which follows directly if the
struct is packed. -/
private def pairTy (packed : Bool) (p : MirTy) : MirTy :=
  .struct_ (match packed with
    | true => ⟨9920, 12, 2, [0, 4]⟩
    | false => ⟨9921, 16, 3, [0, 8]⟩) [.int .i32 false, p]

/-- Guards `tb_local_packs_pointer`, `tb_packs_reference`, `tb_packs_raw_ptr`,
and `tb_packs_fn_ptr`: no local may reach a packed struct with a pointer. -/
theorem refute_tb_local_packs_pointer :
    let u8Ty : MirTy := .int .i8 false
    let admits (p : MirTy) :=
      [false, true].map fun packed =>
        isSupportedTbLocalTy (.rawPtr .mut (pairTy packed p))
    admits (.ref .shared u8Ty) = [true, false] ∧
      admits (.rawPtr .shared u8Ty) = [true, false] ∧
      admits (.fnPtr 1) = [true, false] ∧
      admits (.int .i64 false) = [true, true] ∧
      isSupportedTbLocalTy (pairTy true (.fnPtr 1)) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `tb_init_state_counts_fn_ptrs` and `tb_counts_fn_ptrs_everywhere`: a
run of a program with raw pointers knows whether the program can read a function
pointer, also through a raw pointer and in another body than the first. Guard
`tb_default_counts_fn_ptrs`: a run that is not watched assumes that it can. -/
theorem refute_tb_run_counts_fn_ptrs :
    let body : Body := {
      argumentCount := 0
      isUnsafe := false
      identity := "guard::tb_fn_ptrs"
      locals := [.unit]
      basicBlocks := [{ statements := [], terminator := .return_ }] }
    let counts (ty : MirTy) (second : MirTy := .bool)
        (runs : RunWatch := watchedRuns) :=
      let program := dummyTbProg
        { body with locals := [.unit, ty, .rawPtr .mut .bool] }
      match initStateTbWith (runs := runs)
          { program with
            bodies := program.bodies ++
              [{ body with locals := [.unit, second] }] }
          { bodyMeta := [] } ⟨[], ⟨[]⟩⟩ with
      | .ok st => some st.run.fnPtrs
      | .error _ => none
    counts (.fnPtr 1) = some true ∧
      counts (.rawPtr .mut (.fnPtr 1)) = some true ∧
      counts .bool (second := .fnPtr 1) = some true ∧
      counts (.rawPtr .mut (.int .i64 false)) = some false ∧
      counts .bool (runs := unwatchedRuns) = some true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `tb_init_state_made_fn_ptrs`, `tb_init_state_unsafe_fn_ptrs`,
`tb_made_fn_ptr_constant_type`, `tb_made_fn_ptr_reified_type`,
`tb_unsafe_fn_ptr_source`, and `tb_unsafe_fn_ptr_projection`: a watched run
records which function pointers the program makes, as constants in statements
and terminators or from function items, and which of their types it converts to
that of an `unsafe fn`. It does not know the type of a part of a local. -/
theorem refute_tb_run_records_fn_ptrs :
    let body : Body := {
      argumentCount := 0
      locals := [.unit]
      basicBlocks := [{ statements := [], terminator := .return_ }] }
    let target : Place := { localId := 1 }
    let function (id callee : Nat) : Operand :=
      .constant ⟨.fnPtr id, .fnPtr callee⟩
    let toUnsafe (source : Operand) (id : Nat) : StatementKind :=
      .assign target (.cast .unsafeFnPointer source (.fnPtr id))
    let maker : Body := { body with
      locals := [.unit, .fnPtr 1]
      basicBlocks := [{
        statements := [
          .assign target
            (.reifyFnPtr 3 (.constant ⟨.fnDef 9, .zeroSized⟩) (.fnPtr 1)),
          .assign target (.use (function 2 4)),
          toUnsafe (.move target) 6,
          toUnsafe (function 3 5) 7,
          toUnsafe (.copy { target with projection := [.deref] }) 8]
        terminator := .callIndirect .rust (function 4 6)
          [function 5 7] target none .unreachable }] }
    let program := dummyTbProg body
    (match initStateTbWith (runs := watchedRuns)
        { program with bodies := program.bodies ++ [maker] }
        { bodyMeta := [] } ⟨[], ⟨[]⟩⟩ with
      | .ok st => some (st.run.madeFnPtrs, st.run.unsafeFnPtrs)
      | .error _ => none) =
      some ([(4, 7), (5, 8), (1, 4), (2, 5), (3, 6)], [(1, 6), (3, 7)]) :=
  rfl

end GuardMutation
