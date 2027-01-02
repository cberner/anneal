-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.V2ReturnMem
public import Anneal.MirWp.V2StepShield

public section

/-!
# Steps of a panic that unwinds

`V2StepShield` has the steps of a panic under `--panic abort`, which end the
run. Under `--panic unwind`, a panic follows the `UnwindAction` of its
terminator: it enters a cleanup block of the same frame, or it goes on in the
caller, up to the frame where the run started. That ends the run with
`TerminalOut.unwound`.

`evalStepV2_assert_panic`, `evalStepV2_coreCall_panic`, and
`evalStepV2_panicAbort_panic` say that each of the three ways to panic is
`evalUnwindPanicV2`, in any frame. `evalUnwindPanicV2_cleanup` and
`evalUnwindPanicV2_root` compute it for a cleanup block and for the first
frame, and `evalStepV2_unwindResume_root` ends the run after cleanup.
`evalStepV2_assert_ok` is the step of an assertion that holds.

`assert!` and `panic!` have a string constant as their message, which adds an
allocation to the memory (`messageMemoryV2`). `evalStepV2_panicMessage_panic`
covers these panics, and `extractReturnMemoryV2_message` says that the caller
does not see the allocation. `evalStepV2_panicMessage_entry_ok` puts both
together for a function that has not changed the memory before it panics.
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-! ## The frame that panics -/

/-- In the only frame, `evalSingleFrameUnwindPanicV2` is
`evalUnwindPanicV2`. -/
private theorem evalSingleFrameUnwindPanicV2_eq {p : Program} {body : Body}
    {f : FrameState} {m : MemoryState} {cm : CallerMemory} {uw : UnwindAction} :
    evalSingleFrameUnwindPanicV2 body f m cm p.panicStrategy uw
        p.hasLocalPanicHandler =
      evalUnwindPanicV2 p body f [] m cm uw := by
  unfold evalSingleFrameUnwindPanicV2 evalUnwindPanicV2
  cases p.hasLocalPanicHandler with
  | true => rfl
  | false =>
    cases p.panicStrategy with
    | abort => cases uw <;> rfl
    | unwind =>
      cases uw with
      | cleanup t =>
        dsimp only
        cases Trusted.MirSemantics.getElem? body.basicBlocks t with
        | none => rfl
        | some bb => dsimp only; cases bb.cleanup <;> rfl
      | continue_ =>
        dsimp only
        cases deallocateFrameLocalsV2 m f.locals <;> rfl
      | terminate | unreachable => rfl

/-- An outer frame does not change a panic that leaves it alone. -/
private theorem attachCallers_unwindPanic {p : Program} {body : Body}
    {f : FrameState} {callers : List FrameState} {m : MemoryState}
    {cm : CallerMemory} {uw : UnwindAction}
    (hUw : (fun
      | .continue_ => false
      | .unreachable | .terminate | .cleanup _ => true) uw = true) :
    attachCallers callers (evalUnwindPanicV2 p body f [] m cm uw) =
      evalUnwindPanicV2 p body f callers m cm uw := by
  cases callers with
  | nil => rfl
  | cons c cs =>
    unfold evalUnwindPanicV2
    cases p.hasLocalPanicHandler with
    | true => rfl
    | false =>
      cases uw with
      | continue_ => cases hUw
      | terminate | unreachable => cases p.panicStrategy <;> rfl
      | cleanup t =>
        cases p.panicStrategy with
        | abort => rfl
        | unwind =>
          dsimp only
          cases Trusted.MirSemantics.getElem? body.basicBlocks t with
          | none => rfl
          | some bb => dsimp only; cases bb.cleanup <;> rfl

/-- A panic in the only frame ends the run, after the frame's locals are
gone. -/
theorem evalUnwindPanicV2_root {p : Program} {body : Body} {f : FrameState}
    {m m1 : MemoryState} {cm : CallerMemory}
    (hLocal : p.hasLocalPanicHandler = false)
    (hPs : p.panicStrategy = .unwind)
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1) :
    evalUnwindPanicV2 p body f [] m cm .continue_ =
      .done (.unwound (extractReturnMemoryV2 cm m1 [])) := by
  unfold evalUnwindPanicV2
  rw [ite_bool_false hLocal, hPs]
  dsimp only
  rw [hDealloc]
  rfl

/-- A panic enters the cleanup block of its terminator. -/
theorem evalUnwindPanicV2_cleanup {p : Program} {body : Body}
    {f : FrameState} {callers : List FrameState} {m : MemoryState}
    {cm : CallerMemory} {target : BasicBlockId} {bb : BasicBlock}
    (hLocal : p.hasLocalPanicHandler = false)
    (hPs : p.panicStrategy = .unwind)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks target = some bb)
    (hCleanup : bb.cleanup = true) :
    evalUnwindPanicV2 p body f callers m cm (.cleanup target) =
      .step (stackStateV2 ({ f with blockIdx := target, stmtIdx := 0 } ::
        callers) cm m) := by
  unfold evalUnwindPanicV2
  rw [ite_bool_false hLocal, hPs]
  dsimp only
  rw [hBB]
  dsimp only
  rw [ite_bool_true hCleanup]

/-- Locals without memory of their own do not change the memory when their
frame ends. -/
theorem deallocateFrameLocalsV2_of_noMemory {m : MemoryState} :
    ∀ {locals : List LocalSlot},
      (locals.all fun
        | .indirect _ => false
        | .dead | .immediate _ | .partialTuple _ | .movedEnumDiscr _ =>
          true) = true →
      deallocateFrameLocalsV2 m locals = .ok m
  | [], _ => rfl
  | slot :: rest, h => by
    have hRest := deallocateFrameLocalsV2_of_noMemory (m := m)
      (V2Memory.Internal.bool_and_right h)
    unfold deallocateFrameLocalsV2
    cases slot with
    | indirect _ => cases V2Memory.Internal.bool_and_left h
    | dead | immediate _ | partialTuple _ | movedEnumDiscr _ => exact hRest

/-! ## Steps -/

/-- A terminator that can panic, in any frame, is evaluated by
`evalTerminatorV2` or, when the panic goes on in the caller, by
`evalUnwindableTermWithCallersV2`. -/
private theorem evalStepV2_mayPanic {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {uw : UnwindAction}
    {res : List FrameState → StepResult State TerminalOut}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hPs : p.panicStrategy = .unwind)
    (hTerm : (∃ cond expected msg target,
        bb.terminator = .assert cond expected msg target uw) ∨
      (∃ op args dst target,
        bb.terminator = .coreCall op args dst target uw))
    (hSingle : evalTerminatorV2 body bb f m cm p.panicStrategy
      p.hasLocalPanicHandler p.overflowChecks = res [])
    (hAttach : uw ≠ .continue_ → attachCallers callers (res []) = res callers)
    (hMulti : uw = .continue_ → callers ≠ [] →
      evalUnwindableTermWithCallersV2 p body bb f callers m cm = res callers) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) = res callers := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen]
  cases hTerm with
  | inl h | inr h =>
    let ⟨_, _, _, _, hT⟩ := h
    rw [hT]
    cases callers with
    | nil => exact hSingle
    | cons c cs =>
      rw [hPs]
      dsimp only
      cases uw with
      | continue_ => exact hMulti rfl (by intro h; cases h)
      | unreachable | terminate | cleanup _ =>
        dsimp only
        rw [← hPs, hSingle]
        exact hAttach (by intro h; cases h)

/-- An assertion that holds goes on at its target. -/
theorem evalStepV2_assert_ok {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m m1 : MemoryState} {cond : Operand} {expected : Bool}
    {msg : AssertKind} {target : BasicBlockId} {uw : UnwindAction}
    {locals1 : List LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .assert cond expected msg target uw)
    (hCond : evalPrimitiveOperandV2 body.locals f.locals m cond =
      .ok (.bool expected, locals1, m1)) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2 ({ f with
        blockIdx := target
        stmtIdx := 0
        locals := locals1 } :: callers) cm m1) := by
  have hSingle : evalTerminatorV2 body bb f m cm p.panicStrategy
      p.hasLocalPanicHandler p.overflowChecks =
      jumpToBlock { f with locals := locals1 } m1 cm target := by
    unfold evalTerminatorV2
    rw [hTerm]; dsimp only
    rw [hCond]; dsimp only
    rw [ite_bool_true (beq_self_eq_true expected)]
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen, hTerm]
  dsimp only
  cases callers with
  | nil => exact hSingle
  | cons c cs =>
    have hMulti : evalUnwindableTermWithCallersV2 p body bb f (c :: cs) m cm =
        attachCallers (c :: cs)
          (jumpToBlock { f with locals := locals1 } m1 cm target) := by
      unfold evalUnwindableTermWithCallersV2
      cases hPs : p.panicStrategy with
      | abort => rw [hPs] at hSingle; dsimp only; rw [hSingle]
      | unwind =>
        rw [hTerm]; dsimp only
        rw [hCond]; dsimp only
        rw [ite_bool_true (beq_self_eq_true expected)]
    cases hPs : p.panicStrategy with
    | abort =>
      rw [hPs] at hSingle
      cases uw <;> (dsimp only; rw [hSingle]; rfl)
    | unwind =>
      rw [hPs] at hSingle
      cases uw with
      | continue_ => exact hMulti
      | unreachable | terminate | cleanup _ =>
        dsimp only; rw [hSingle]; rfl

/-- An assertion that fails is a panic. -/
theorem evalStepV2_assert_panic {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m m1 : MemoryState} {cond : Operand} {expected : Bool}
    {msg : AssertKind} {target : BasicBlockId} {uw : UnwindAction}
    {locals1 : List LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .assert cond expected msg target uw)
    (hCond : evalPrimitiveOperandV2 body.locals f.locals m cond =
      .ok (.bool (!expected), locals1, m1))
    (hPs : p.panicStrategy = .unwind)
    (hMsg : assertMsgMayPanicV2 msg p.overflowChecks = true := by rfl) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      evalUnwindPanicV2 p body { f with locals := locals1 } callers m1 cm
        uw := by
  have hNe : ((!expected) == expected) = false := by cases expected <;> rfl
  refine evalStepV2_mayPanic (uw := uw)
    (res := fun cs => evalUnwindPanicV2 p body { f with locals := locals1 } cs
      m1 cm uw) hBody hBB hStmt hLen hPs (.inl ⟨_, _, _, _, hTerm⟩) ?_ ?_ ?_
  · unfold evalTerminatorV2
    rw [hTerm]; dsimp only
    rw [hCond]; dsimp only
    rw [ite_bool_false hNe, ite_bool_true hMsg]
    exact evalSingleFrameUnwindPanicV2_eq
  · intro h
    exact attachCallers_unwindPanic (by
      cases uw with
      | continue_ => exact False.elim (h rfl)
      | unreachable | terminate | cleanup _ => rfl)
  · intro _ _
    unfold evalUnwindableTermWithCallersV2
    rw [hPs, hTerm]; dsimp only
    rw [hCond]; dsimp only
    rw [ite_bool_false hNe, ite_bool_true hMsg]

/-- A call of a `core` or `alloc` function that panics by contract, such as
indexing a `Vec` out of bounds, is a panic. -/
theorem evalStepV2_coreCall_panic {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m m1 : MemoryState} {op : CoreCallOp}
    {args : List Operand} {dst : Place} {target : BasicBlockId}
    {uw : UnwindAction} {dstTy : MirTy} {typedArgs : List (MirTy × Val)}
    {locals1 : List LocalSlot} {slot : LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some dstTy)
    (hArgs : evalArgOperandsV2 body.locals f.locals m args =
      .ok (typedArgs, locals1, m1))
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId = some slot)
    (hNeDead : slot ≠ .dead)
    (hPan : execCoreCallOpWithMemOutcome m1 op typedArgs dstTy = .panicked)
    (hPs : p.panicStrategy = .unwind)
    (hAdm : coreCallOperandsAdmittedV2 f.locals op args dst = true :=
      by rfl)
    (hDispatch : execCoreCallOpInBodyOutcome body m1 op typedArgs dstTy =
      execCoreCallOpWithMemOutcome m1 op typedArgs dstTy := by rfl) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      evalUnwindPanicV2 p body { f with locals := locals1 } callers m1 cm
        uw := by
  -- The terminator selects the evaluator by the operation, so set its outcome
  -- aside before a case distinction on the operation.
  have hOut : ∀ {out : CoreCallOutcome} {res : StepResult State TerminalOut}
      {onOk : Val → MemoryState → StepResult State TerminalOut},
      out = .panicked →
      (match out with
        | .fault k => .fault k
        | .panicked => res
        | .ok v m' => onOk v m') = res := by
    intro out res onOk h
    rw [h]
  refine evalStepV2_mayPanic (uw := uw)
    (res := fun cs => evalUnwindPanicV2 p body { f with locals := locals1 } cs
      m1 cm uw) hBody hBB hStmt hLen hPs (.inr ⟨_, _, _, _, hTerm⟩) ?_ ?_ ?_
  · unfold evalTerminatorV2
    rw [hTerm]; dsimp only
    rw [ite_bool_false (by rw [hEmp, hAdm]; rfl), hDstTy]; dsimp only
    rw [hArgs]; dsimp only
    rw [hLive]
    cases slot with
    | dead => exact False.elim (hNeDead rfl)
    | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
      dsimp only
      refine (hOut ?_).trans evalSingleFrameUnwindPanicV2_eq
      cases op <;> first | exact hPan | exact hDispatch.trans hPan
  · intro h
    exact attachCallers_unwindPanic (by
      cases uw with
      | continue_ => exact False.elim (h rfl)
      | unreachable | terminate | cleanup _ => rfl)
  · intro _ _
    unfold evalUnwindableTermWithCallersV2
    rw [hPs, hTerm]; dsimp only
    rw [ite_bool_false (by rw [hEmp, hAdm]; rfl), hDstTy]; dsimp only
    rw [hArgs]; dsimp only
    rw [hLive]
    cases slot with
    | dead => exact False.elim (hNeDead rfl)
    | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
      dsimp only
      refine hOut ?_
      cases op <;> first | exact hPan | exact hDispatch.trans hPan

/-- `CoreCallOp.panicAbort`, which stands for `panic!` and for the panicking
branch of `assert!`, is a panic. -/
theorem evalStepV2_panicAbort_panic {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m m1 : MemoryState} {args : List Operand}
    {dst : Place} {uw : UnwindAction} {typedArgs : List (MirTy × Val)}
    {locals1 : List LocalSlot} {slot : LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall .panicAbort args dst none uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some .never)
    (hSlot : Trusted.MirSemantics.getElem? f.locals dst.localId = some slot)
    (hNotDead : (match slot with
      | .immediate _ | .indirect _ => true
      | .dead | .partialTuple _ | .movedEnumDiscr _ => false) = true)
    (hArgs : evalArgOperandsV2 body.locals f.locals m args =
      .ok (typedArgs, locals1, m1))
    (hVal : validatePanicAbortArgs m1 typedArgs = .ok ())
    (hPs : p.panicStrategy = .unwind) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      evalUnwindPanicV2 p body { f with locals := locals1 } callers m1 cm
        uw := by
  refine evalStepV2_mayPanic (uw := uw)
    (res := fun cs => evalUnwindPanicV2 p body { f with locals := locals1 } cs
      m1 cm uw) hBody hBB hStmt hLen hPs (.inr ⟨_, _, _, _, hTerm⟩) ?_ ?_ ?_
  · unfold evalTerminatorV2
    rw [hTerm]; dsimp only
    rw [ite_bool_false (by rw [hEmp]; rfl), hDstTy, hSlot]
    cases slot with
    | dead | partialTuple _ | movedEnumDiscr _ => cases hNotDead
    | immediate _ | indirect _ =>
      dsimp only
      rw [hArgs]; dsimp only
      rw [hVal]
      exact evalSingleFrameUnwindPanicV2_eq
  · intro h
    exact attachCallers_unwindPanic (by
      cases uw with
      | continue_ => exact False.elim (h rfl)
      | unreachable | terminate | cleanup _ => rfl)
  · intro _ _
    unfold evalUnwindableTermWithCallersV2
    rw [hPs, hTerm]; dsimp only
    rw [ite_bool_false (by rw [hEmp]; rfl), hDstTy, hSlot]
    cases slot with
    | dead | partialTuple _ | movedEnumDiscr _ => cases hNotDead
    | immediate _ | indirect _ =>
      dsimp only
      rw [hArgs]; dsimp only
      rw [hVal]

/-! ## Panics with a string constant as their message -/

/-- The memory after the evaluation of a string constant, which gets an
allocation of its own. -/
@[expose] noncomputable def messageMemoryV2 (m : MemoryState)
    (bytes : List RodataByte) (align : Nat) : MemoryState :=
  { m with
    nextAllocId := m.nextAllocId + 1
    allocations :=
      { allocId := m.nextAllocId
        bytes := bytes.map rodataByteToAllocByte
        alignLog2 := align
        mutability := .shared
        live := true } :: m.allocations }

/-- The pointer of a reference to part of a string constant in allocation
`id`. -/
@[expose] def constantStrPtr (id : AllocId) (off : Nat) : PtrVal :=
  ⟨some id, UInt64.ofNat off, .isize⟩

/-- A reference to a string constant is valid while the constant is in memory.
The other hypotheses are checks of `evalRodataRefConstV2`, which are closed
terms for a constant. -/
theorem constantStr_valid {m : MemoryState} {id : AllocId}
    {bytes : List RodataByte} {align off len : Nat}
    (hFind : findAllocation id m.allocations = some {
      allocId := id, bytes := bytes.map rodataByteToAllocByte,
      alignLog2 := align, mutability := .shared, live := true })
    (hTot : Nat.blt ((UInt64.ofNat len).toNat * 1) isizeMaxBytes = true)
    (hInB : Nat.ble ((UInt64.ofNat off).toNat + (UInt64.ofNat len).toNat * 1)
      (bytes.map rodataByteToAllocByte).length = true)
    (hInit : isSliceAllInit (((bytes.map rodataByteToAllocByte).drop
      (UInt64.ofNat off).toNat).take ((UInt64.ofNat len).toNat * 1)) = true)
    (hUtf8 : (if Nat.beq (UInt64.ofNat len).toNat 0 then true else
      let sl := ((bytes.map rodataByteToAllocByte).drop
        (UInt64.ofNat off).toNat).take (UInt64.ofNat len).toNat
      if !Nat.beq sl.length (UInt64.ofNat len).toNat then false
      else match initBytes? sl with
        | none => false
        | some raw => validUtf8Bytes raw) = true) :
    refValidInMem m .shared .str
        (.slicePtr (constantStrPtr id off) (UInt64.ofNat len)) = .ok () ∧
      strSliceUtf8InMem m (constantStrPtr id off) (UInt64.ofNat len) =
        true := by
  let roAlloc : Allocation := {
    allocId := id, bytes := bytes.map rodataByteToAllocByte,
    alignLog2 := align, mutability := .shared, live := true }
  let len64 : UInt64 := UInt64.ofNat len
  have hFind : findAllocation id m.allocations = some roAlloc := hFind
  have hAlign : isAligned roAlloc (UInt64.ofNat off).toNat 0 = true := by
    unfold isAligned
    have hMod : Nat.mod (UInt64.ofNat off).toNat (Nat.pow 2 0) = 0 :=
      Nat.mod_one _
    rw [hMod]; rfl
  constructor
  · unfold refValidInMem sliceFromRawPartsCheck sliceRefRawCheck
    dsimp only [constantStrPtr]
    rw [ite_bool_false (by rw [hTot]; rfl), hFind]
    dsimp only
    have hInB' : isInBounds roAlloc (UInt64.ofNat off).toNat
        (len64.toNat * 1) = true := hInB
    rw [ite_bool_false (by rw [hInB', hAlign]; rfl)]
    rw [ite_bool_false (b := Mutability.beq .shared .mut &&
      Nat.blt 0 (len64.toNat * 1) &&
      !Mutability.beq roAlloc.mutability .mut) rfl]
    dsimp only
    rw [ite_bool_false (by rw [hInit]; rfl)]
  · unfold strSliceUtf8InMem
    dsimp only [constantStrPtr]
    cases hZ : Nat.beq (UInt64.ofNat len).toNat 0 with
    | true => rfl
    | false =>
      rw [ite_bool_false rfl, hFind]
      rw [hZ, ite_bool_false rfl] at hUtf8
      exact hUtf8

/-- The constant is in the memory that `evalRodataRefConstV2` returns. -/
theorem find_messageMemoryV2 (m : MemoryState) (bytes : List RodataByte)
    (align : Nat) :
    findAllocation m.nextAllocId (messageMemoryV2 m bytes align).allocations =
      some { allocId := m.nextAllocId
             bytes := bytes.map rodataByteToAllocByte
             alignLog2 := align
             mutability := .shared
             live := true } := by
  unfold messageMemoryV2 findAllocation
  dsimp only
  rw [Nat.beq_refl]
  rfl

/-- `evalOperandToSlotV2` of a string constant, as an argument of a panic. The
hypotheses are those of `constantStr_valid`, and the other checks of
`evalRodataRefConstV2`. -/
theorem evalOperandToSlotV2_constantStr {localsDecl : List MirTy}
    {locals : List LocalSlot} {m : MemoryState} {bytes : List RodataByte}
    {align off len : Nat}
    (hHdr : (!Nat.blt bytes.length isizeMaxBytes || !Nat.ble align 29 ||
      !Nat.blt off (Nat.pow 2 (TargetLayoutProfile.ptrBits inferInstance))) =
      false)
    (hLenLt : Nat.blt len
      (Nat.pow 2 (TargetLayoutProfile.ptrBits inferInstance)) = true)
    (hValid : refValidInMem (messageMemoryV2 m bytes align) .shared .str
      (.slicePtr (constantStrPtr m.nextAllocId off) (UInt64.ofNat len)) =
      .ok ())
    (hStr : strSliceUtf8InMem (messageMemoryV2 m bytes align)
      (constantStrPtr m.nextAllocId off) (UInt64.ofNat len) = true) :
    evalOperandToSlotV2 localsDecl locals m
        (.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩) =
      .ok (.ref .shared .str, some (.slicePtr
        (constantStrPtr m.nextAllocId off) (UInt64.ofNat len)), locals,
        messageMemoryV2 m bytes align) := by
  let m1 := messageMemoryV2 m bytes align
  let ptr := constantStrPtr m.nextAllocId off
  let len64 : UInt64 := UInt64.ofNat len
  unfold evalOperandToSlotV2 evalRodataRefConstV2
  dsimp only
  rw [ite_bool_false hHdr]
  dsimp only [allocRodataMemory, MemoryState.reserveAllocId]
  rw [ite_bool_false (by rw [hLenLt]; rfl)]
  change (match refValidInMem m1 .shared .str (.slicePtr ptr len64) with
    | .error k => Except.error k
    | .ok () =>
      if !strSliceUtf8InMem m1 ptr len64 then
        Except.error FaultKind.unsupported
      else
        Except.ok (MirTy.ref Mutability.shared MirTy.str,
          some (Val.slicePtr ptr len64), locals, m1)) = _
  rw [hValid]
  dsimp only
  rw [ite_bool_false (by rw [hStr]; rfl)]

/-- A valid `&str` is a valid message of `CoreCallOp.panicAbort`. -/
theorem validatePanicAbortArgs_ok {m : MemoryState} {id : AllocId}
    {off len : Nat}
    (hValid : refValidInMem m .shared .str
      (.slicePtr (constantStrPtr id off) (UInt64.ofNat len)) = .ok ())
    (hStr : strSliceUtf8InMem m (constantStrPtr id off) (UInt64.ofNat len) =
      true) :
    validatePanicAbortArgs m [(.ref .shared .str, .slicePtr
      (constantStrPtr id off) (UInt64.ofNat len))] = .ok () := by
  unfold validatePanicAbortArgs
  dsimp only
  rw [ite_bool_false (b := !IntWidth.beq (constantStrPtr id off).width .isize)
    rfl, hValid]
  dsimp only
  rw [ite_bool_false (by rw [hStr]; rfl)]

/-- A string constant is a valid argument of `CoreCallOp.panicAbort`. The
hypotheses are the checks of `evalRodataRefConstV2`, which are closed terms for
a constant. -/
theorem panicMessage_ok {localsDecl : List MirTy}
    {locals : List LocalSlot} {m : MemoryState} {bytes : List RodataByte}
    {align off len : Nat}
    (hHdr : (!Nat.blt bytes.length isizeMaxBytes || !Nat.ble align 29 ||
      !Nat.blt off (Nat.pow 2 (TargetLayoutProfile.ptrBits inferInstance))) =
      false)
    (hLenLt : Nat.blt len
      (Nat.pow 2 (TargetLayoutProfile.ptrBits inferInstance)) = true)
    (hTot : Nat.blt ((UInt64.ofNat len).toNat * 1) isizeMaxBytes = true)
    (hInB : Nat.ble ((UInt64.ofNat off).toNat + (UInt64.ofNat len).toNat * 1)
      (bytes.map rodataByteToAllocByte).length = true)
    (hInit : isSliceAllInit (((bytes.map rodataByteToAllocByte).drop
      (UInt64.ofNat off).toNat).take ((UInt64.ofNat len).toNat * 1)) = true)
    (hUtf8 : (if Nat.beq (UInt64.ofNat len).toNat 0 then true else
      let sl := ((bytes.map rodataByteToAllocByte).drop
        (UInt64.ofNat off).toNat).take (UInt64.ofNat len).toNat
      if !Nat.beq sl.length (UInt64.ofNat len).toNat then false
      else match initBytes? sl with
        | none => false
        | some raw => validUtf8Bytes raw) = true) :
    ∃ typedArgs : List (MirTy × Val),
      evalArgOperandsV2 localsDecl locals m
        [.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩] =
        .ok (typedArgs, locals, messageMemoryV2 m bytes align) ∧
      validatePanicAbortArgs (messageMemoryV2 m bytes align) typedArgs =
        .ok () := by
  let ⟨hValid, hStr⟩ := constantStr_valid
    (find_messageMemoryV2 m bytes align) hTot hInB hInit hUtf8
  refine ⟨_, ?_, validatePanicAbortArgs_ok hValid hStr⟩
  unfold evalArgOperandsV2
  rw [evalOperandToSlotV2_constantStr hHdr hLenLt hValid hStr]
  rfl

/-- `evalStepV2_panicAbort_panic` for a message that is a string constant, as
in the MIR of `assert!`. -/
theorem evalStepV2_panicMessage_panic {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {bytes : List RodataByte}
    {align off len : Nat} {dst : Place} {uw : UnwindAction} {slot : LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall .panicAbort
      [.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩]
      dst none uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some .never)
    (hSlot : Trusted.MirSemantics.getElem? f.locals dst.localId = some slot)
    (hNotDead : (match slot with
      | .immediate _ | .indirect _ => true
      | .dead | .partialTuple _ | .movedEnumDiscr _ => false) = true)
    (hPs : p.panicStrategy = .unwind)
    (hHdr : (!Nat.blt bytes.length isizeMaxBytes || !Nat.ble align 29 ||
      !Nat.blt off (Nat.pow 2 (TargetLayoutProfile.ptrBits inferInstance))) =
      false := by rfl)
    (hLenLt : Nat.blt len
      (Nat.pow 2 (TargetLayoutProfile.ptrBits inferInstance)) = true := by rfl)
    (hTot : Nat.blt ((UInt64.ofNat len).toNat * 1) isizeMaxBytes = true :=
      by rfl)
    (hInB : Nat.ble ((UInt64.ofNat off).toNat + (UInt64.ofNat len).toNat * 1)
      (bytes.map rodataByteToAllocByte).length = true := by rfl)
    (hInit : isSliceAllInit (((bytes.map rodataByteToAllocByte).drop
      (UInt64.ofNat off).toNat).take ((UInt64.ofNat len).toNat * 1)) = true :=
      by rfl)
    (hUtf8 : (if Nat.beq (UInt64.ofNat len).toNat 0 then true else
      let sl := ((bytes.map rodataByteToAllocByte).drop
        (UInt64.ofNat off).toNat).take (UInt64.ofNat len).toNat
      if !Nat.beq sl.length (UInt64.ofNat len).toNat then false
      else match initBytes? sl with
        | none => false
        | some raw => validUtf8Bytes raw) = true := by rfl) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      evalUnwindPanicV2 p body f callers (messageMemoryV2 m bytes align) cm
        uw :=
  let ⟨_, hArgs, hVal⟩ := panicMessage_ok hHdr hLenLt hTot hInB hInit hUtf8
  evalStepV2_panicAbort_panic hBody hBB hStmt hLen hTerm hEmp hDstTy hSlot
    hNotDead hArgs hVal hPs

/-- A panic does not change the memory of the caller if the run before it only
added allocations (`added`), and if these are no longer live. The message is
gone for the caller, too. -/
theorem extractReturnMemoryV2_message {cm : CallerMemory} {m : MemoryState}
    {added : List Allocation} {bytes : List RodataByte} {align : Nat}
    (hCM : validCallerMemory cm = true)
    (hNew : ∀ a, a ∈ cm.allocations → a.allocId < m.nextAllocId)
    (hAdded : m.allocations = cm.allocations ++ added)
    (hGone : calleeLiveAllocations (allocIdsOf cm.allocations) [] added =
      []) :
    extractReturnMemoryV2 cm (messageMemoryV2 m bytes align) [] = cm := by
  cases cm with
  | mk allocs =>
    have hFind : ∀ a, a ∈ allocs →
        findAllocation a.allocId (messageMemoryV2 m bytes align).allocations =
          some a := by
      intro a ha
      unfold messageMemoryV2
      dsimp only
      rw [findAllocation_cons_ne (Nat.ne_of_gt (hNew a ha)), hAdded]
      exact findAllocation_append_left
        (findAllocation_in_allocIdsValid [] allocs [] (fun _ h => by cases h)
          (fun _ h => by cases h) hCM a ha)
    unfold extractReturnMemoryV2 extractCallerMemory
    rw [extractCallerAllocations_of_found _ allocs hFind]
    unfold messageMemoryV2
    dsimp only
    rw [calleeLiveAllocations_cons_shared rfl, hAdded,
      calleeLiveAllocations_append,
      calleeLiveAllocations_nil_of_sub (fun _ h => mem_allocIdsOf h)]
    change CallerMemory.mk (allocs ++
      calleeLiveAllocations (allocIdsOf allocs) [] added) = _
    rw [hGone, List.append_nil]

/-- The panic of a failed `assert!` in the only frame, if the run has not
changed the memory and no local is in memory. -/
theorem evalStepV2_panicMessage_entry_ok {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {cm : CallerMemory}
    {bytes : List RodataByte} {align off len : Nat} {dst : Place}
    {slot : LocalSlot}
    (hCM : validCallerMemory cm = true)
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall .panicAbort
      [.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩]
      dst none .continue_)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some .never)
    (hSlot : Trusted.MirSemantics.getElem? f.locals dst.localId = some slot)
    (hNotDead : (match slot with
      | .immediate _ | .indirect _ => true
      | .dead | .partialTuple _ | .movedEnumDiscr _ => false) = true)
    (hNoMemory : (f.locals.all fun
      | .indirect _ => false
      | .dead | .immediate _ | .partialTuple _ | .movedEnumDiscr _ =>
        true) = true)
    (hLocal : p.hasLocalPanicHandler = false)
    (hPs : p.panicStrategy = .unwind)
    (hHdr : (!Nat.blt bytes.length isizeMaxBytes || !Nat.ble align 29 ||
      !Nat.blt off (Nat.pow 2 (TargetLayoutProfile.ptrBits inferInstance))) =
      false := by rfl)
    (hLenLt : Nat.blt len
      (Nat.pow 2 (TargetLayoutProfile.ptrBits inferInstance)) = true := by rfl)
    (hTot : Nat.blt ((UInt64.ofNat len).toNat * 1) isizeMaxBytes = true :=
      by rfl)
    (hInB : Nat.ble ((UInt64.ofNat off).toNat + (UInt64.ofNat len).toNat * 1)
      (bytes.map rodataByteToAllocByte).length = true := by rfl)
    (hInit : isSliceAllInit (((bytes.map rodataByteToAllocByte).drop
      (UInt64.ofNat off).toNat).take ((UInt64.ofNat len).toNat * 1)) = true :=
      by rfl)
    (hUtf8 : (if Nat.beq (UInt64.ofNat len).toNat 0 then true else
      let sl := ((bytes.map rodataByteToAllocByte).drop
        (UInt64.ofNat off).toNat).take (UInt64.ofNat len).toNat
      if !Nat.beq sl.length (UInt64.ofNat len).toNat then false
      else match initBytes? sl with
        | none => false
        | some raw => validUtf8Bytes raw) = true := by rfl) :
    evalStepV2 p (stateV2 f cm (entryMemoryWithCaller cm)) =
      .done (.unwound cm) := by
  rw [evalStepV2_panicMessage_panic hBody hBB hStmt hLen hTerm hEmp hDstTy
    hSlot hNotDead hPs hHdr hLenLt hTot hInB hInit hUtf8,
    evalUnwindPanicV2_root hLocal hPs
      (deallocateFrameLocalsV2_of_noMemory hNoMemory),
    extractReturnMemoryV2_message hCM (entry_allocId_lt cm)
      (List.append_nil _).symm rfl]

/-! ## After cleanup -/

/-- `UnwindResume` in the frame where the run started ends the run, after the
frame's locals are gone. -/
theorem evalStepV2_unwindResume_root {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {cm : CallerMemory}
    {m m1 : MemoryState}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .unwindResume)
    (hCleanup : bb.cleanup = true)
    (hLocal : p.hasLocalPanicHandler = false)
    (hPs : p.panicStrategy = .unwind)
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1) :
    evalStepV2 p (stackStateV2 [f] cm m) =
      .done (.unwound (extractReturnMemoryV2 cm m1 [])) := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen, hTerm]
  dsimp only
  unfold evalTerminatorV2
  rw [hTerm]; dsimp only
  rw [ite_bool_false (by rw [hCleanup, hLocal]; rfl), hPs]; dsimp only
  rw [hDealloc]

end Anneal.MirWp

end
