-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.SimpLemmas
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Trusted.Concurrency

public section

namespace Anneal.WeakMem.TbProtectorProof

open Trusted.MirAst
open Trusted.MirSemantics
open Trusted.Concurrency

/-!
# Concurrent Tree Borrows `FnExit` Protector Clock Witnesses (`T3a`)

Pass-1-compliant (`0` `sorry`, `0` banned tactics, `0` `._unsafe_rec`,
standard axioms only) kernel-checked positive and negative-mutant witnesses
over `Trusted.MirSemantics.{State, TreeBorrows}` and `Trusted.Concurrency`'s
concurrent Tree Borrows machine (`evalConcStepV3Tb`, `ConcStepV3Tb`,
`ConcReachesV3Tb`):

1. `refValidInMemTb_unsafeCell_uninit_ok` (plus companions): `refValidInMemTb`
   accepts uninitialized `&UnsafeCell<MaybeUninit<u64>>`, uninitialized
   `&UnsafeCell<u64>`, and structs with uninitialized `frozen = false` spans
   while still rejecting uninitialized `frozen = true` spans.
2. `tb_fn_exit_unsafecell_no_spurious_access` (plus `tb_reborrow_cell_empty`):
   `tbExitCallFrameAccesses` returns `[]` for a frame protecting only `.cell`
   (`UnsafeCell`) tags, proving zero false protector races on interior-mutable
   cells.
3. `tb_fn_exit_protector_sync_ok`: Positive 2-thread execution witness in
   `evalConcStepV3Tb` where Thread 0 exits a callee holding a protected
   `&mut u64` (`FnExit` protector release writes to `MemoryCellClocks`),
   performs an `Ordering::Release` atomic store, Thread 1 performs a matching
   `Ordering::Acquire` atomic load joining Thread 0's `hbCur`, and Thread 1
   then writes `42` to the `u64` with zero UB.
4. `tb_fn_exit_protector_unsync_race_faults` (plus
   `tb_fn_exit_direct_concurrent_write_faults`): Negative mutant witnesses in
   `evalConcStepV3Tb` proving that dropping `Release`/`Acquire` to `Relaxed`
   or racing a direct concurrent write with `FnExit` protector release fails
   closed with `.fault .undefined`.
-/

/-! ## 1. Shared Types, Encodings, and Helpers -/

@[expose] def u32Ty : MirTy := .int .i32 false
@[expose] def u64Ty : MirTy := .int .i64 false
@[expose] def atomicU64Ty : MirTy := .atomic u64Ty

/-- `core::mem::MaybeUninit<u64>` layout (`union { uninit: (), value: u64 }`).
-/
@[expose] def maybeUninitU64Ty : MirTy :=
  .union_ { id := 1, size := 8, alignLog2 := 3, fieldOffsets := [0, 0] }
    [.unit, u64Ty]

/-- Mixed frozen/unfrozen 2-field struct (`{ frozen_u32: u32, cell_u32: u32 }`).
-/
@[expose] def mixedPairTy : MirTy :=
  .struct_ { id := 2, size := 8, alignLog2 := 2, fieldOffsets := [0, 4] }
    [u32Ty, u32Ty]

/-- `core::sync::atomic::Ordering` enum (`0..4` = Relaxed..SeqCst). -/
@[expose] def ordEnumTy : EnumTy :=
  { id := 100
    tagRepr := .scalar .i8 false
    discrWidth := .i8
    discrSigned := false
    discriminants := [0, 1, 2, 3, 4] }

@[expose] def u64Bytes (b0 : UInt8) : List AllocByte :=
  [ .init b0 none, .init 0 none, .init 0 none, .init 0 none,
    .init 0 none, .init 0 none, .init 0 none, .init 0 none ]

@[expose] def u32Bytes (b0 : UInt8) : List AllocByte :=
  [ .init b0 none, .init 0 none, .init 0 none, .init 0 none ]

@[expose] def uninitBytes (n : Nat) : List AllocByte :=
  List.replicate n AllocByte.uninit

@[expose] def ptrVal (aid : AllocId) : Val :=
  .ptr ⟨some aid, UInt64.ofNat 0, .isize⟩

/-! ## 2. Witness 1: Opaque `UnsafeCell` & Freeze-Span Validation -/

@[expose] def uninitCellMem : MemoryState :=
  { nextAllocId := 2
    allocations := [{
      allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := uninitBytes 8
      live := true }] }

/-- Witness 1 (`refValidInMemTb_unsafeCell_uninit_ok`): `refValidInMemTb`
accepts an uninitialized `&UnsafeCell<MaybeUninit<u64>>` (live, in-bounds,
aligned allocation with all `.uninit` bytes), closing Check 2 blocker #1. -/
theorem refValidInMemTb_unsafeCell_uninit_ok :
    refValidInMemTb uninitCellMem .shared (.unsafeCell maybeUninitU64Ty)
      (ptrVal 1) { isFreeze := false } none = .ok () :=
  rfl

/-- Companion witness: `refValidInMemTb` also accepts uninitialized
`&UnsafeCell<u64>` without decoding its `.uninit` bytes. -/
theorem refValidInMemTb_unsafeCell_u64_uninit_ok :
    refValidInMemTb uninitCellMem .shared (.unsafeCell u64Ty)
      (ptrVal 1) { isFreeze := false } none = .ok () :=
  rfl

/-- Companion witness: `entryRefsValidTb` returns `true` for an uninitialized
`&UnsafeCell<MaybeUninit<u64>>` entry parameter. -/
theorem entryRefsValidTb_unsafeCell_uninit_ok :
    entryRefsValidTb { localFacts := [(1, { isFreeze := false })] }
      uninitCellMem 1 [.ref .shared (.unsafeCell maybeUninitU64Ty)]
      [ptrVal 1] = true :=
  rfl

@[expose] def mixedPairFacts : MiriTypeFacts :=
  { isFreeze := false
    freezeSpans := [
      { offset := 0, size := 4, frozen := true },
      { offset := 4, size := 4, frozen := false }
    ] }

@[expose] def mixedPairUnfrozenUninitMem : MemoryState :=
  { nextAllocId := 2
    allocations := [{
      allocId := 1
      alignLog2 := 2
      mutability := .mut
      bytes := u32Bytes 11 ++ uninitBytes 4
      live := true }] }

@[expose] def mixedPairFrozenUninitMem : MemoryState :=
  { nextAllocId := 2
    allocations := [{
      allocId := 1
      alignLog2 := 2
      mutability := .mut
      bytes := uninitBytes 4 ++ u32Bytes 22
      live := true }] }

/-- Companion witness: under `freezeSpans`, uninitialized bytes inside a
`frozen = false` field are skipped while initialized `frozen = true` fields
pass validation. -/
theorem refValidInMemTb_mixed_struct_unfrozen_uninit_ok :
    refValidInMemTb mixedPairUnfrozenUninitMem .shared mixedPairTy
      (ptrVal 1) mixedPairFacts none = .ok () :=
  rfl

/-- Negative control: uninitialized bytes inside a `frozen = true` field
still fail closed with `.error .undefined`. -/
theorem refValidInMemTb_mixed_struct_frozen_uninit_faults :
    refValidInMemTb mixedPairFrozenUninitMem .shared mixedPairTy
      (ptrVal 1) mixedPairFacts none = .error .undefined :=
  rfl

/-! ## 3. Witness 2: `.cell` Protectors Emit Zero Synthetic Accesses -/

@[expose] def cellProtectorTbState : MiriTbState :=
  { frames := [{ frameId := 2, protectedTags := [(1, 2)] }]
    allocTrees := [{
      allocId := 1
      tree := [
        { tag := 1, parent := none, children := [2] },
        { tag := 2, parent := some 1, children := [] }
      ]
      segments := [{
        offset := 0
        size := 8
        entries := [
          { tag := 1
            loc := { perm := .unique, accessed := true, sifa := .none } },
          { tag := 2
            loc := { perm := .cell, accessed := true, sifa := .write } }
        ]
      }]
    }] }

/-- Witness 2 (`tb_fn_exit_unsafecell_no_spurious_access`):
`tbExitCallFrameAccesses` returns `[]` for a call frame protecting only
`.cell` (`UnsafeCell`) tags, preventing spurious protector races. -/
theorem tb_fn_exit_unsafecell_no_spurious_access :
    tbExitCallFrameAccesses uninitCellMem cellProtectorTbState 2 = [] :=
  rfl

/-- Companion witness: `FnEntry` reborrow of `&UnsafeCell<T>` (`isFreeze =
false`, shared) emits zero synthetic parent accesses for any `(aid, off, sz)`.
-/
theorem tb_fn_entry_unsafecell_no_spurious_access (aid off : Nat) :
    ∀ sz : Nat,
      tbReborrowTagRangedAccesses (some 2) aid 2 .shared false .fnEntry
        true { isFreeze := false } off sz = []
  | 0 => rfl
  | _ + 1 => rfl

/-! ## 4. Two-Thread MIR Program & Initial Concurrent Tree Borrows State -/

/-- Thread 0 caller (`defId = 0`): invokes `t0_callee(&mut u64)` in `bb0`,
then stores `1` to `&AtomicU64` with ordering `storeOrdIdx` in `bb1`, then
returns in `bb2`. -/
@[expose] def t0CallerBody (storeOrdIdx : Nat) : Body :=
  { identity := "t3a::t0_caller"
    isUnsafe := true
    argumentCount := 2
    locals := [.unit, .ref .mut u64Ty, .ref .shared atomicU64Ty, .unit]
    basicBlocks := [
      { statements := []
        terminator :=
          .call 1 [.copy ⟨1, []⟩] ⟨3, []⟩ (some 1) .continue_ },
      { statements := []
        terminator :=
          .coreCall (.atomicStore u64Ty)
            [.copy ⟨2, []⟩,
             .constant ⟨u64Ty, .scalar (BitVec.ofNat 128 1)⟩,
             .constant ⟨.enum ordEnumTy,
               .scalar (BitVec.ofNat 128 storeOrdIdx)⟩]
            ⟨3, []⟩ (some 2) .continue_ },
      { statements :=
          [.assign ⟨0, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))]
        terminator := .return_ }
    ] }

/-- Thread 0 callee (`defId = 1`): takes a protected `&mut u64` and returns
immediately without performing any explicit MIR read/write on the `u64`.
Only `FnExit` protector release accesses allocation 1. -/
@[expose] def t0CalleeBody : Body :=
  { identity := "t3a::t0_callee"
    isUnsafe := false
    argumentCount := 1
    locals := [.unit, .ref .mut u64Ty]
    basicBlocks := [{
      statements := []
      terminator := .return_
    }] }

/-- Thread 1 worker (`defId = 2`): loads `&AtomicU64` with ordering
`loadOrdIdx` in `bb0`, then writes `42` through `*mut u64` in `bb1`. -/
@[expose] def t1WorkerBody (loadOrdIdx : Nat) : Body :=
  { identity := "t3a::t1_worker"
    isUnsafe := true
    argumentCount := 2
    locals := [.unit, .rawPtr .mut u64Ty, .ref .shared atomicU64Ty, u64Ty]
    basicBlocks := [
      { statements := []
        terminator :=
          .coreCall (.atomicLoad u64Ty)
            [.copy ⟨2, []⟩,
             .constant ⟨.enum ordEnumTy,
               .scalar (BitVec.ofNat 128 loadOrdIdx)⟩]
            ⟨3, []⟩ (some 1) .continue_ },
      { statements := [
          .assign ⟨1, [.deref]⟩
            (.use (.constant ⟨u64Ty, .scalar (BitVec.ofNat 128 42)⟩)),
          .assign ⟨0, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))
        ]
        terminator := .return_ }
    ] }

/-- 2-thread Profile v3 program parameterized by store/load ordering codes
(`0 = Relaxed`, `1 = Release`, `2 = Acquire`). -/
@[expose] def tbSyncProg (storeOrdIdx loadOrdIdx : Nat) : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [
      t0CallerBody storeOrdIdx,
      t0CalleeBody,
      t1WorkerBody loadOrdIdx
    ] }

@[expose] def tbSyncCallerMem : CallerMemory :=
  ⟨[
    { allocId := 1, alignLog2 := 3, mutability := .mut
      bytes := u64Bytes 0, live := true },
    { allocId := 2, alignLog2 := 3, mutability := .mut
      bytes := u64Bytes 0, live := true }
  ]⟩

@[expose] def tbSyncMem0 : MemoryState :=
  { nextAllocId := 3
    allocations := tbSyncCallerMem.allocations }

/-- Borrow trees for allocations 1 (`u64` with protected `.unique` tag 2 in
frame 2) and 2 (`AtomicU64` with `.cell` tags 4 and 5 in frames 1 and 3). -/
@[expose] def tbSyncTbState0 : MiriTbState :=
  { frames := [
      { frameId := 2, protectedTags := [(1, 2)] },
      { frameId := 1, protectedTags := [(2, 4)] },
      { frameId := 3, protectedTags := [(2, 5)] }
    ]
    allocTrees := [
      { allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [{
          offset := 0
          size := 8
          entries := [
            { tag := 1
              loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2
              loc := { perm := .unique, accessed := true, sifa := .none } }
          ]
        }] },
      { allocId := 2
        tree := [
          { tag := 3, parent := none, children := [4, 5] },
          { tag := 4, parent := some 3, children := [] },
          { tag := 5, parent := some 3, children := [] }
        ]
        segments := [{
          offset := 0
          size := 8
          entries := [
            { tag := 3
              loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 4
              loc := { perm := .cell, accessed := true, sifa := .write } },
            { tag := 5
              loc := { perm := .cell, accessed := true, sifa := .write } }
          ]
        }] }
    ] }

@[expose] def t0CalleeFrame0 : FrameTb :=
  { frameId := 2
    frame := {
      defId := 1, blockIdx := 0, stmtIdx := 0
      locals := [
        .immediate (some .unit),
        .immediate (some (ptrVal 1))
      ]
      retDst? := some ⟨3, []⟩
      retTarget? := some 1
    }
    localTags := [.none, .ptrTag (some 2)] }

@[expose] def t0CallerFrame0 : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [
        .immediate none,
        .immediate (some (ptrVal 1)),
        .immediate (some (ptrVal 2)),
        .immediate none
      ]
    }
    localTags := [.none, .ptrTag (some 1), .ptrTag (some 4), .none] }

@[expose] def t1WorkerFrame0 : FrameTb :=
  { frameId := 3
    frame := {
      defId := 2, blockIdx := 0, stmtIdx := 0
      locals := [
        .immediate none,
        .immediate (some (ptrVal 1)),
        .immediate (some (ptrVal 2)),
        .immediate none
      ]
    }
    localTags := [.none, .ptrTag (some 1), .ptrTag (some 5), .none] }

@[expose] noncomputable def tbSyncState0 : ConcurrentStateTb :=
  { mem := tbSyncMem0
    callerMem := tbSyncCallerMem
    tbState := tbSyncTbState0
    nextFrameId := 4
    nextTag := 6
    memTags := []
    allocRootTags := [(1, 1), (2, 3)]
    exposedTags := []
    concExtras := [
      AllocConcExtra.emptyFor 1,
      AllocConcExtra.emptyFor 2
    ]
    threads := [
      initConcThreadStateTb 0 [t0CalleeFrame0, t0CallerFrame0],
      initConcThreadStateTb 1 [t1WorkerFrame0]
    ]
    sGlobalSc := []
    futexTable := [] }

@[expose] def cT0FnExit : ConcChoice := ⟨0, .stepNormal⟩
@[expose] def cT0FlagStore : ConcChoice :=
  ⟨0, .atomicSelect 0 (.pos .mid) (.pos (.right .mid)) false⟩
@[expose] def cT1FlagLoad : ConcChoice :=
  ⟨1, .atomicSelect 1 .bot .bot false⟩
@[expose] def cT1DataWrite : ConcChoice := ⟨1, .stepNormal⟩

/-- Run a finite sequence of scheduler choices under `evalConcStepV3Tb`. -/
@[expose] noncomputable def runStepsV3Tb (p : Program)
    (progMeta : TbProgramMeta) :
    List ConcChoice → ConcurrentStateTb →
      StepResult ConcurrentStateTb TerminalOut
  | [], s => .step s
  | c :: cs, s =>
    match evalConcStepV3Tb p progMeta c s with
    | .step s' => runStepsV3Tb p progMeta cs s'
    | other => other

/-- Helper returning `true` iff `s` stepped without fault and wrote `b0` to
byte 0 of allocation `1`. -/
@[expose] noncomputable def stepWroteDataByte (b0 : UInt8) :
    StepResult ConcurrentStateTb TerminalOut → Bool
  | .step s =>
    match findAllocation 1 s.mem.allocations with
    | some a =>
      match a.bytes with
      | .init v _ :: _ => v == b0
      | _ => false
    | none => false
  | _ => false

private def callerAt (block : Nat) : FrameTb :=
  { t0CallerFrame0 with frame :=
    { t0CallerFrame0.frame with
      blockIdx := block
      locals := [.immediate none, .immediate (some (ptrVal 1)),
        .immediate (some (ptrVal 2)), .immediate (some .unit)] } }

/-- State immediately after the callee exits. Each byte of the
protected word carries the implicit write. The flag is unchanged and
the caller is about to perform the store. Materialize the state once
so both schedules check the same prefix without reducing it again at
each access to a clock, thread, or allocation. -/
private noncomputable def afterExit : ConcurrentStateTb :=
  let written : MemoryCellClocks := { naWrite := (0, 1), naRead := [], atomicOps := none }
  let data := { AllocConcExtra.emptyFor 1 with
    cellClocks := [(7,written), (6,written), (5,written), (4,written),
      (3,written), (2,written), (1,written), (0,written)] }
  let t0 := initConcThreadStateTb 0 [callerAt 1]
  { tbSyncState0 with
    tbState := { tbSyncTbState0 with frames :=
      [{ frameId := 1, protectedTags := [(2, 4)] },
       { frameId := 3, protectedTags := [(2, 5)] }] }
    concExtras := [data, AllocConcExtra.emptyFor 2]
    threads := [{ t0 with hbClocks := { t0.hbClocks with hbCur := [2] } },
      initConcThreadStateTb 1 [t1WorkerFrame0]] }

private theorem run_exit (store load : Nat) (cs : List ConcChoice) :
    runStepsV3Tb (tbSyncProg store load) { bodyMeta := [] }
      (cT0FnExit :: cs) tbSyncState0 =
    runStepsV3Tb (tbSyncProg store load) { bodyMeta := [] } cs afterExit := by
  have step : evalConcStepV3Tb (tbSyncProg store load) { bodyMeta := [] }
      cT0FnExit tbSyncState0 = .step afterExit := rfl
  rw [runStepsV3Tb.eq_2, step]

/-- Checkpoints after the store and after the load. The release
publishes a view and a clock which the acquire joins. The relaxed
pair sees the same value but does not synchronize. -/
private noncomputable def flagState (sync loaded : Bool) : ConcurrentStateTb :=
  let last := DenseTime.pos (.right .mid)
  let view : MoView := [((2, 0), last)]
  let written : MemoryCellClocks := {
    naWrite := (0, 0), naRead := []
    atomicOps := some {
      readVec := if loaded then [0, 1] else []
      writeVec := [2], byteSize := some 8
      wordBase := 0 } }
  let flag := { AllocConcExtra.emptyFor 2 with
    cellClocks := [(7,written), (6,written), (5,written), (4,written),
      (3,written), (2,written), (1,written), (0,written)]
    atomicPools := [{ off := 0, size := 8, msgs := [
      { fromTs := .bot, toTs := .pos .mid, bytes := u64Bytes 0
        relMoView := [], relHbClock := [], sRel := [] },
      { fromTs := .pos .mid, toTs := last, bytes := u64Bytes 1
        relMoView := if sync then view else []
        relHbClock := if sync then [2] else []
        sRel := [] }] }]
    moHighWater := [(7,last), (6,last), (5,last), (4,last),
      (3,last), (2,last), (1,last), (0,last)] }
  let t0 := initConcThreadStateTb 0 [callerAt 2]
  let worker := { t1WorkerFrame0 with frame :=
    { t1WorkerFrame0.frame with
      blockIdx := 1
      locals := [.immediate none, .immediate (some (ptrVal 1)),
        .immediate (some (ptrVal 2)),
        .immediate (some (.scalar ⟨.i64, false, BitVec.ofNat 128 1⟩))] } }
  let t1 := initConcThreadStateTb 1 [worker]
  let reader := { t1 with
    moCur := if sync then view ++ view else view
    moAcq := if sync then view else []
    hbClocks := { t1.hbClocks with
      hbCur := if sync then [2, 2] else [0, 2]
      hbFenceAcq := if sync then [2] else [] }
    scMixed := true }
  { afterExit with
    mem := { tbSyncMem0 with allocations := [
      { allocId := 1, alignLog2 := 3, mutability := .mut
        bytes := u64Bytes 0, live := true },
      { allocId := 2, alignLog2 := 3, mutability := .mut
        bytes := u64Bytes 1, live := true }] }
    tbState := { afterExit.tbState with
      allocTrees := afterExit.tbState.allocTrees.take 1 ++ [
        { allocId := 2
          tree := [
            { tag := 3, parent := none, children := [4, 5] },
            { tag := 4, parent := some 3, children := [] },
            { tag := 5, parent := some 3, children := [] }]
          segments := [{
            offset := 0, size := 8
            entries := [
              { tag := 3
                loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 4
                loc := {
                  perm := .cell, accessed := true
                  sifa := if loaded then .read else .none } },
              { tag := 5
                loc := {
                  perm := .cell, accessed := true
                  sifa := if loaded then .none else .write } }] }] }] }
    concExtras := afterExit.concExtras.take 1 ++ [flag]
    threads := [
      { t0 with
        moCur := view, scMixed := true
        hbClocks := { t0.hbClocks with hbCur := [3] } },
      if loaded then reader else initConcThreadStateTb 1 [t1WorkerFrame0]] }

private theorem run_release (cs : List ConcChoice) :
    runStepsV3Tb (tbSyncProg 1 2) { bodyMeta := [] }
      (cT0FlagStore :: cs) afterExit =
    runStepsV3Tb (tbSyncProg 1 2) { bodyMeta := [] } cs (flagState true false) := by
  have step : evalConcStepV3Tb (tbSyncProg 1 2) { bodyMeta := [] }
      cT0FlagStore afterExit = .step (flagState true false) := rfl
  rw [runStepsV3Tb.eq_2, step]

private theorem run_relaxed (cs : List ConcChoice) :
    runStepsV3Tb (tbSyncProg 0 0) { bodyMeta := [] }
      (cT0FlagStore :: cs) afterExit =
    runStepsV3Tb (tbSyncProg 0 0) { bodyMeta := [] } cs (flagState false false) := by
  have step : evalConcStepV3Tb (tbSyncProg 0 0) { bodyMeta := [] }
      cT0FlagStore afterExit = .step (flagState false false) := rfl
  rw [runStepsV3Tb.eq_2, step]

private theorem run_acquire (cs : List ConcChoice) :
    runStepsV3Tb (tbSyncProg 1 2) { bodyMeta := [] }
      (cT1FlagLoad :: cs) (flagState true false) =
    runStepsV3Tb (tbSyncProg 1 2) { bodyMeta := [] } cs (flagState true true) := by
  have step : evalConcStepV3Tb (tbSyncProg 1 2) { bodyMeta := [] }
      cT1FlagLoad (flagState true false) = .step (flagState true true) := rfl
  rw [runStepsV3Tb.eq_2, step]

private theorem run_relaxed_load (cs : List ConcChoice) :
    runStepsV3Tb (tbSyncProg 0 0) { bodyMeta := [] }
      (cT1FlagLoad :: cs) (flagState false false) =
    runStepsV3Tb (tbSyncProg 0 0) { bodyMeta := [] } cs (flagState false true) := by
  have step : evalConcStepV3Tb (tbSyncProg 0 0) { bodyMeta := [] }
      cT1FlagLoad (flagState false false) = .step (flagState false true) := rfl
  rw [runStepsV3Tb.eq_2, step]

/-! ## 5. Witness 3: Synchronized `FnExit` + `Release`/`Acquire` Succeeds -/

/-- Witness 3 (`tb_fn_exit_protector_sync_ok`): Positive 2-thread execution
in `evalConcStepV3Tb`. Thread 0 exits its callee frame (`FnExit` protector
release writes `naWrite = (0, 1)` to `MemoryCellClocks` and releases frame 2),
performs an `Ordering::Release` store of `1` to `flag`, Thread 1 performs an
`Ordering::Acquire` load of `1` joining Thread 0's `hbCur`, and Thread 1
writes `42` to the `u64` with zero UB. -/
theorem tb_fn_exit_protector_sync_ok :
    stepWroteDataByte 42
      (runStepsV3Tb (tbSyncProg 1 2) { bodyMeta := [] }
        [cT0FnExit, cT0FlagStore, cT1FlagLoad, cT1DataWrite]
        tbSyncState0) = true := by
  rw [run_exit, run_release, run_acquire] <;> rfl

/-! ## 6. Witness 4: Unsynchronized `FnExit` Protector Race Fails Closed -/

/-- Witness 4 (`tb_fn_exit_protector_unsync_race_faults`): Negative mutant of
`tb_fn_exit_protector_sync_ok` changing ONLY `Release`/`Acquire` (`1`, `2`)
to `Relaxed`/`Relaxed` (`0`, `0`). Even though Thread 0's callee performs no
explicit MIR write and releases its TB protector at `FnExit`, `FnExit` records
Thread 0's clock `(0, 1)` in `MemoryCellClocks`, so Thread 1's unsynchronized
write fails closed with `.fault .undefined`. -/
theorem tb_fn_exit_protector_unsync_race_faults :
    runStepsV3Tb (tbSyncProg 0 0) { bodyMeta := [] }
      [cT0FnExit, cT0FlagStore, cT1FlagLoad, cT1DataWrite]
      tbSyncState0 = .fault .undefined := by
  rw [run_exit, run_relaxed, run_relaxed_load] <;> rfl

/-- Control: in the `Relaxed` negative mutant, the first 3 steps (`FnExit`,
`Relaxed` store, `Relaxed` load) succeed cleanly, isolating the
`.fault .undefined` to Thread 1's unsynchronized write at step 4. -/
theorem tb_fn_exit_unsync_prefix_ok :
    (match runStepsV3Tb (tbSyncProg 0 0) { bodyMeta := [] }
        [cT0FnExit, cT0FlagStore, cT1FlagLoad] tbSyncState0 with
     | .step _ => true
     | _ => false) = true := by
  rw [run_exit, run_relaxed, run_relaxed_load] <;> rfl

/-- State where Thread 1 has directly written to allocation 1 (`naWrite =
(1, 1)`) without any happens-before synchronization with Thread 0
(`hbCur = [1]`), while Thread 0 is poised at `FnExit` of its callee holding
protected `&mut u64`. -/
@[expose] noncomputable def tbDirectRaceState0 : ConcurrentStateTb :=
  let racedCell : MemoryCellClocks :=
    { naWrite := (1, 1), naRead := [], atomicOps := none }
  let alloc1Extra : AllocConcExtra :=
    { allocId := 1
      initCell := racedCell
      cellClocks := []
      atomicPools := []
      moHighWater := [] }
  { tbSyncState0 with
    concExtras := [alloc1Extra, AllocConcExtra.emptyFor 2] }

/-- Companion negative witness: when Thread 1 has concurrently written to the
`u64` without synchronization, Thread 0's `FnExit` protector release step
itself in `evalConcStepV3Tb` fails closed with `.fault .undefined`. -/
theorem tb_fn_exit_direct_concurrent_write_faults :
    evalConcStepV3Tb (tbSyncProg 1 2) { bodyMeta := [] }
      cT0FnExit tbDirectRaceState0 = .fault .undefined :=
  rfl

/-- Control: sequential `miriExitCallFrame` succeeds on `tbDirectRaceState0`
alone, proving that `tb_fn_exit_direct_concurrent_write_faults` is caught
specifically by the weak-memory `FnExit` protector clock check. -/
theorem tb_fn_exit_direct_race_seq_tb_ok :
    (match miriExitCallFrame tbDirectRaceState0.mem
        tbDirectRaceState0.tbState 2 with
     | .ok _ => true
     | .err _ _ => false) = true :=
  rfl

/-! ## 7. Witness 5: Threads Keep Heap Handles Apart from Raw Pointers -/

/-- The first step of Thread 0 in `tb_fn_exit_protector_sync_ok`, if its caller
and callee bodies have one more dead local each, of the given types. -/
@[expose] noncomputable def handleApartStep (inCaller inCallee : MirTy) :
    StepResult ConcurrentStateTb TerminalOut :=
  let more (ty : MirTy) (b : Body) : Body :=
    { b with locals := b.locals ++ [ty] }
  let dead (f : FrameTb) : FrameTb :=
    { f with
      frame := { f.frame with locals := f.frame.locals ++ [.immediate none] }
      localTags := f.localTags ++ [.none] }
  evalConcStepV3Tb
    { tbSyncProg 1 2 with
      bodies := [more inCaller (t0CallerBody 1), more inCallee t0CalleeBody,
        t1WorkerBody 2] }
    { bodyMeta := [] } cT0FnExit
    { tbSyncState0 with
      threads := [
        initConcThreadStateTb 0 [dead t0CalleeFrame0, dead t0CallerFrame0],
        initConcThreadStateTb 1 [t1WorkerFrame0]] }

/-- Witness 5 (`tb_thread_heap_handle_raw_ptr_unsupported`): a thread does not
take a step if one of its frames has a heap handle and another a raw pointer.
Either alone is supported. -/
theorem tb_thread_heap_handle_raw_ptr_unsupported :
    let vec : MirTy := .ref .mut (.vec (.int .i8 false))
    let raw : MirTy := .rawPtr .mut u64Ty
    let runs := fun (r : StepResult ConcurrentStateTb TerminalOut) =>
      match r with
      | .step _ => true
      | .done _ | .fault _ => false
    handleApartStep vec raw = .fault .unsupported ∧
      handleApartStep raw vec = .fault .unsupported ∧
      runs (handleApartStep vec vec) = true ∧
      runs (handleApartStep raw raw) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

end Anneal.WeakMem.TbProtectorProof

end
