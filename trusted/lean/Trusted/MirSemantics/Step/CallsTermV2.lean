-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.State
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.CoreContracts
public import Trusted.MirSemantics.AllocContracts
public import Trusted.MirSemantics.Step.V1Core
public import Trusted.MirSemantics.Step.PlacesV2
public import Trusted.MirSemantics.Step.RvaluesV2
public import Trusted.MirSemantics.Step.AssignV2
public import Trusted.MirSemantics.Step.CoreDispatchV2

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-!
# Small-Step Execution Cluster: `CallsTermV2` (`Trusted.MirSemantics.Step.CallsTermV2`)

Profile v2 call, return, terminator, and `evalStepV2` rules.
-/

/-- Whether local `localId` of `locals` is an `.indirect` stack allocation. -/
noncomputable def localIsIndirectV2 (locals : List LocalSlot)
    (localId : LocalId) : Bool :=
  match getElem? locals localId with
  | some (.indirect _) => true
  | _ => false

/-- Whether a Profile v2 call would pass an argument that already lives in
memory, mirroring Profile v1's `evalCallArg`: a `move` of an `.indirect`
local (which upstream passes in place, `FnArg::InPlace`), or a `copy` of an
`.indirect` local when the call also moves an argument. -/
noncomputable def callInPlaceArgsV2 (locals : List LocalSlot)
    (args : List Operand) : Bool :=
  let hasMove : Bool :=
    args.any (fun a => match a with | .move _ => true | _ => false)
  args.any (fun a =>
    match a with
    | .move place => localIsIndirectV2 locals place.localId
    | .copy place => hasMove && localIsIndirectV2 locals place.localId
    | .constant _ => false)

/-- Operand admission for a `.coreCall`, checked by `evalTerminatorV2` before
the operands are evaluated:
- For operations that overwrite `*dest` in memory
  (`.rangeNext`, `.sliceNext`, `.iterator`, `.memReplace`, `.memSwap`,
  `.optionTake`, `.sliceCopyFromSlice`, `.sliceCopyWithin`, `.sliceSortByKey`,
  `VecOp.memTake`, `VecOp.pop`, `VecOp.remove`, `VecOp.swapRemove`,
  `BTreeSetOp.insert`, `.maybeUninitWrite`, `execMemReplace`, `execMemSwap`,
  `execMaybeUninitWrite`):
  - The moved operands and the destination must be pairwise distinct
    unprojected locals (`moveDefinitelyDisjoint`), as for `evalCallV2`.
  - The destination local must not live in memory (`localIsIndirectV2`). Only
    a local in memory can overlap `*dest`, and Profile v2 does not model a
    result write that overlaps the write through `dest` (`.unsupported`).
  - A `.memReplace` whose type owns heap buffers (`tyHasHeapHandleV2`) must
    move its source (`Operand.move`) or pass a constant (`Operand.constant`,
    whose active variant is already restricted to heap-free owned data). A copy
    would give each buffer two owners.
- For raw-pointer core calls (`.ptrIsNull`, `.ptrNull`,
  `.ptrSliceFromRawParts`, `.ptrIsAligned`, `.ptrReadUnaligned`,
  `.ptrWriteUnaligned`, `.neonLd1`, `.neonSt1`, `.ptrCopyNonoverlapping`,
  `.ptrCopyFromNonoverlapping`, `.ptrRead`, `.ptrWrite`, `.ptrCopy`,
  `.ptrCopyFrom`, `.ptrSwap`, `.nonNullNewUnchecked`, `.ptrCast`),
  Option calls with explicit fallback, expect or borrow, and the
  reference-taking `MaybeUninit` calls (`.maybeUninitAsPtr`,
  `.maybeUninitAsMutPtr`, `.maybeUninitAssumeInitRead`,
  `.maybeUninitAssumeInitRef`, `.maybeUninitAssumeInitMut`), which are
  regular Rust functions
  (`InstanceKind::Item`) where upstream Miri unconditionally writes uninit
  and installs a `Mutable` protector on an `.indirect` destination in
  `init_stack_frame` and passes moved `.indirect` arguments in place
  (`FnArg::InPlace` with `protectArgument`):
  - Require `moveDefinitelyDisjoint args dst`, `!callInPlaceArgsV2 locals args`,
    and `!localIsIndirectV2 locals dst.localId` (mirroring `evalCallV2`),
    failing closed with `.unsupported` on self-aliasing or in-place calls such
    as `x = read_unaligned(&raw const x)` or
    `write_unaligned(&raw mut x, x)`. -/
noncomputable def coreCallOperandsAdmittedV2 (locals : List LocalSlot)
    (op : CoreCallOp) (args : List Operand) (dst : Place) : Bool :=
  match op with
  | .memReplace ty =>
    moveDefinitelyDisjoint args dst &&
      !localIsIndirectV2 locals dst.localId &&
      (match args with
       | [_, .move _] | [_, .constant _] => true
       | _ => !tyHasHeapHandleV2 ty)
  -- A by-value Result transfers ownership of the active payload.
  -- The residual's Ok type is Infallible, independent of the final Ok.
  | .tryBranchResult ok err =>
    !(tyHasHeapHandleV2 ok || tyHasHeapHandleV2 err) ||
    (moveDefinitelyDisjoint args dst && !localIsIndirectV2 locals dst.localId &&
      match args with
      | [.move ⟨_, []⟩] => true
      | _ => false)
  | .fromResidualResult _ err =>
    !tyHasHeapHandleV2 err ||
    (moveDefinitelyDisjoint args dst && !localIsIndirectV2 locals dst.localId &&
      match args with
      | [.move ⟨_, []⟩] => true
      | _ => false)
  | .cowFromVec | .cowIntoOwned
  | .vecIntoIter | .sliceTake | .sliceMap | .sliceTakeWhile =>
    moveDefinitelyDisjoint args dst && !localIsIndirectV2 locals dst.localId &&
      match args with
      | .move ⟨_, []⟩ :: _ => true
      | _ => false
  | .rangeNext
  | .sliceNext
  | .sliceCopyFromSlice _
  | .sliceCopyWithin _
  | .rangeLen | .rangeClone | .sliceWindows
  | .boundAsRef | .boundMapBytes | .vecIndexFull
  | .arcAsBytes | .arcCloneBytes | .sliceToVecBytes | .strToString | .stringAsStr
  | .cowAsBytes | .cowClone | .cowFromSlice | .vecIntoIterNext
  | .sliceSortByKey _
  | .iterator _
  | .memSwap _ | .optionTake _ | .maybeUninitWrite _
  | .vec (.memTake _) | .vec .pop | .vec .remove | .vec .swapRemove
  | .btreeSet (.insert _) =>
    moveDefinitelyDisjoint args dst && !localIsIndirectV2 locals dst.localId
  | .manuallyDropNew ty | .manuallyDropIntoInner ty =>
    match args with
    | [.move _] | [.constant _] => true
    | _ => !tyHasHeapHandleV2 ty
  | .ptrIsNull _ _ | .ptrNull _ _ | .ptrSliceFromRawParts _ _
  | .ptrIsAligned _ _ | .ptrReadUnaligned _ _
  | .ptrWriteUnaligned _ | .ptrCopyNonoverlapping _ _
  | .neonLd1 _ | .neonSt1 _
  | .ptrCopyFromNonoverlapping _ | .nonNullNewUnchecked _ | .ptrCast _
  | .sliceAsPtr _ | .sliceAsMutPtr _
  | .sliceFromRawParts _ | .sliceFromRawPartsMut _ =>
    moveDefinitelyDisjoint args dst &&
      !callInPlaceArgsV2 locals args &&
      !localIsIndirectV2 locals dst.localId
  | .optionBorrow _ _ | .optionExpect _ | .optionFallback false
  | .maybeUninitAsPtr _ | .maybeUninitAsMutPtr _
  | .maybeUninitAssumeInitRead _ | .maybeUninitAssumeInitRef _
  | .maybeUninitAssumeInitMut _ =>
    moveDefinitelyDisjoint args dst &&
      !callInPlaceArgsV2 locals args &&
      !localIsIndirectV2 locals dst.localId
  | .ptrRead _ _ | .ptrWrite _ | .ptrCopy _ _ | .ptrCopyFrom _ | .ptrSwap _
  | .ptrOffset _ _ | .ptrSub _ _ | .ptrWrappingOffset _ _ | .ptrWrappingAdd _ _
  | .ptrWrappingSub _ _ | .ptrByteOffset _ _ | .ptrByteAdd _ _
  | .ptrByteSub _ _ | .ptrWrappingByteOffset _ _ | .ptrWrappingByteAdd _ _
  | .ptrWrappingByteSub _ _ =>
    moveDefinitelyDisjoint args dst &&
      !callInPlaceArgsV2 locals args &&
      !localIsIndirectV2 locals dst.localId
  | _ => true

/-- Allocation ids of the returning frame's in-memory (`.indirect`) locals,
which `rustc` deallocates when it pops the frame. -/
noncomputable def frameLocalAllocIds : List LocalSlot → List AllocId
  | [] => []
  | .indirect mplace :: rest => mplace.allocId :: frameLocalAllocIds rest
  | _ :: rest => frameLocalAllocIds rest

/-- Allocation ids of `allocs`. -/
noncomputable def allocIdsOf : List Allocation → List AllocId
  | [] => []
  | a :: rest => a.allocId :: allocIdsOf rest

/-- Allocations created during the call that are still live on return: the
mutable ones absent from the caller's `callerIds` that are not one of the
returning frame's local allocations (`frameIds`). In Profile v2 these are the
heap buffers of the `Vec` and `Box` contracts
(`Trusted.MirSemantics.AllocContracts`), which outlive the call. Callee
`.rodata` allocations (`.shared`, `isRodataAllocId`) are excluded: no returned
value may point into them (`hasEscapingRodataPtr`). -/
noncomputable def calleeLiveAllocations (callerIds frameIds : List AllocId) :
    List Allocation → List Allocation
  | [] => []
  | a :: rest =>
    if a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId callerIds && natNotElem a.allocId frameIds then
      a :: calleeLiveAllocations callerIds frameIds rest
    else
      calleeLiveAllocations callerIds frameIds rest

/-- Caller-visible memory on a Profile v2 return: the caller's allocations as
updated by the call (`extractCallerMemory`), followed by the heap buffers the
call created and did not free (`calleeLiveAllocations`), so a returned or
grown `Vec`/`Box` buffer is visible to `post`. The returning frame's local
allocations are not visible. -/
noncomputable def extractReturnMemoryV2 (callerMem : CallerMemory)
    (mem : MemoryState) (frameLocals : List LocalSlot) : CallerMemory :=
  ⟨(extractCallerMemory callerMem mem).allocations ++
    calleeLiveAllocations (allocIdsOf callerMem.allocations)
      (frameLocalAllocIds frameLocals) mem.allocations⟩

/-- Whether local `localId` is `r : &mut Vec<T>` or `r : &mut Box<P>`, whose
`Drop` of `(*r)` goes through the `Vec`/`Box` handle readers
(`readVecFromRef`, `readBoxFromRef`) rather than `dropProjectedV2`. -/
noncomputable def isDropHandleRefV2 (bodyLocals : List MirTy)
    (localId : LocalId) : Bool :=
  match getElem? bodyLocals localId with
  | some (.ref .mut (.vec _)) | some (.ref .mut (.box _)) => true
  | _ => false

/-- The `Drop` of the place `(*r).rest` with `r : &mut pt` holding `pv`. It is
the drop half of an assignment through a mutable reference (`*r = v`,
`(*r).f = v`, `(*r).f[i] = v`), which `rustc` lowers to a `Drop` of the old
value followed by the store. `rest` has had its `.index` projections resolved
to `.constantIndex` (`resolveIndexProjsV2`), and `projectMemoryLayoutV2`
admits only field and constant-index projections, bounds-checking the index
against the array length (`.undefined` when out of bounds). A downcast is
`.unsupported`: deinitializing a variant's field in place could leave a niche
enum's tag bytes inconsistent with its payload, so only whole enums are
dropped.

As for writes through `r` (`writePlaceDestV2`), the whole pointee must be live,
mutable, in bounds, and aligned. The leaf value is loaded (`loadIndirectV2`
validates it, and an uninitialized value, which drop elaboration never leaves
behind, is `.unsupported`), its drop glue runs (`dropGlueV2`, which handles
self-recursive values with fuel), and the leaf is deinitialized, as the
unprojected arms do. A leaf type without drop glue, which drop elaboration
never leaves a `Drop` on, a leaf type that is not a supported local type
(which bounds the types `dropGlueV2` reaches), and a pointer without
provenance are `.unsupported`. -/
noncomputable def dropDerefPlaceV2 (mem : MemoryState) (pt : MirTy)
    (pv : PtrVal) (rest : List ProjectionElem) :
    Except FaultKind MemoryState :=
  match layoutOfTyV2 pt, projectMemoryLayoutV2 pt rest, pv.allocId with
  | none, _, _ => .error .unsupported
  | _, .error k, _ => .error k
  | _, _, none => .error .unsupported
  | some ptLay, .ok (leafTy, subOff), some aid =>
    if !isSupportedV2LocalTy leafTy then
      .error .unsupported
    else if !tyNeedsDropV2 leafTy then
      .error .unsupported
    else
      match findAllocation aid mem.allocations with
      | none => .error .undefined
      | some a =>
        if !a.live || !Mutability.beq a.mutability .mut ||
            !isInBounds a pv.offsetBytes.toNat ptLay.size ||
            !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 then
          .error .undefined
        else
          let leaf : MemPlace := ⟨aid, pv.offsetBytes.toNat + subOff⟩
          match loadPlaceLeafAtV2 mem pt rest leafTy leaf with
          | .error k => .error k
          | .ok none => .error .unsupported
          | .ok (some v) =>
            match dropGlueV2 mem leafTy v with
            | .error k => .error k
            | .ok mem1 => deinitPlaceLeafAtV2 mem1 pt rest leafTy leaf

/-- The `Drop` of a projected place `l.rest` rooted at the local `l`, with no
dereference: the drop half of an assignment into a field or element of a
local (`s.f[i] = v`), or the drop of a field a partial move left behind. The
local is first moved to its stack allocation (`promoteLocalToMemory`, as
taking a reference to it does; a local already there stays put), then `rest`
has its `.index` projections resolved (`resolveIndexProjsV2`, `.undefined` on
a dead or uninitialized index local), and the leaf is dropped in place as
through a reference to the local (`dropDerefPlaceV2`), which admits field
and constant-index projections, with constant indices bounds-checked.

A place through a variant (`(l.f as V).i`), which drop elaboration leaves
for the fields a partial move out of the variant did not take, is resolved
by `projectMemoryPlaceV2` instead (which faults unless the tag names `V`).
Its drop glue runs and the field is left in place, as `moveLocalPlaceV2`
leaves a field moved out through a variant: a variant's field may hold a
niche enum's tag, which a later downcast to drop another field reads. MIR
never drops the field again nor drops the enum whole. The leaf type must be
a supported local type with drop glue. A local's stack place starts its
allocation (`allocateStack`), so the pointer is `⟨mp.allocId, 0⟩`; any other
place is `.unsupported`. The locals returned are those after the
promotion. -/
noncomputable def dropLocalPlaceV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (place : Place) :
    Except FaultKind (List LocalSlot × MemoryState) :=
  match promoteLocalToMemory bodyLocals locals mem place.localId with
  | .error k => .error k
  | .ok (lt, mp, locals1, mem1) =>
    if !Nat.beq mp.offset 0 then .error .unsupported else
    match resolveIndexProjsV2 bodyLocals locals1 mem1 place.projection with
    | .error k => .error k
    | .ok resolved =>
      if projsHaveDowncastV2 resolved then
        match projectMemoryPlaceV2 mem1 mp.allocId mp.offset lt [] resolved with
        | .error k => .error k
        | .ok (leafTy, off) =>
          if !isSupportedV2LocalTy leafTy || !tyNeedsDropV2 leafTy then
            .error .unsupported
          else
            match loadPlaceLeafAtV2 mem1 lt resolved leafTy
                ⟨mp.allocId, off⟩ with
            | .error k => .error k
            | .ok none => .error .unsupported
            | .ok (some v) =>
              match dropGlueV2 mem1 leafTy v with
              | .error k => .error k
              | .ok mem2 => .ok (locals1, mem2)
      else
        match dropDerefPlaceV2 mem1 lt
            ⟨some mp.allocId, 0, .isize⟩ resolved with
        | .ok mem2 => .ok (locals1, mem2)
        | .error k => .error k

/-- The `Drop` of a projected place, returning the locals and memory after it:
- `(*r).rest` with `r : &mut pt` (`rest` possibly empty) is
  `dropDerefPlaceV2`, which leaves the locals unchanged. As `rustc` evaluates
  the place before dropping it, the pointer is read first and then every index
  local in `rest` (`resolveIndexProjsV2`); a dead `r` or index local is
  `.undefined`, as for any read of it. A wide pointer (to a slice, which has
  no layout) is `.unsupported`.
- A field `t.i` of a tuple local held directly in its slot, or a field
  chain `(t.i).rest` of one (`moveTuplePathV2`), is moved out of the tuple as
  `move` of the same place is (`readPlaceV2`, which leaves the other fields
  in place, faults on a field already moved out, and leaves a variant's field
  in place), and then its drop glue runs. Its type must be a supported local
  type with drop glue.
- Every other place rooted at a local is `dropLocalPlaceV2`, which drops it
  through the local's stack allocation.
Every other place is `.unsupported`. -/
noncomputable def dropProjectedV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (place : Place) :
    Except FaultKind (List LocalSlot × MemoryState) :=
  match place.projection with
  | .deref :: rest =>
    match getElem? bodyLocals place.localId, getElem? locals place.localId with
    | some (.ref .mut pt), some slot =>
      let ptrRes : Except FaultKind (Option Val) :=
        match slot with
        | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
        | .immediate optVal => .ok optVal
        | .indirect mp => loadIndirectV2 mem (.ref .mut pt) mp
      match ptrRes with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some (.ptr pv)) =>
        match resolveIndexProjsV2 bodyLocals locals mem rest with
        | .error k => .error k
        | .ok resolved =>
          match dropDerefPlaceV2 mem pt pv resolved with
          | .ok mem1 => .ok (locals, mem1)
          | .error k => .error k
      | .ok (some _) => .error .unsupported
    | _, _ => .error .unsupported
  | .field _ _ :: _ =>
    match getElem? bodyLocals place.localId, getElem? locals place.localId with
    | some (.tuple _), some (.immediate _)
    | some (.tuple _), some (.partialTuple _) =>
      match readPlaceV2 bodyLocals locals mem true place with
      | .error k => .error k
      | .ok (_, none, _, _) => .error .unsupported
      | .ok (fTy, some v, locals1, mem1) =>
        if !isSupportedV2LocalTy fTy || !tyNeedsDropV2 fTy then
          .error .unsupported
        else
          match dropGlueV2 mem1 fTy v with
          | .error k => .error k
          | .ok mem2 => .ok (locals1, mem2)
    | _, _ => dropLocalPlaceV2 bodyLocals locals mem place
  | _ :: _ => dropLocalPlaceV2 bodyLocals locals mem place
  | [] => .error .unsupported

/-- Whether a failing `TerminatorKind.assert` with message `msg` initiates a
modeled safe panic under `overflowChecks`:
non-optional safe panics (`boundsCheck`, `overflow .div`, `overflow .rem`,
`divByZero`, `remByZero`) always qualify, optional overflow checks qualify iff
`overflowChecks = true`, and defined nounwind pointer-dereference check panics
(`misalignedPtrDeref`, `nullPtrDeref`) stay fail-closed (`.unsupported`). -/
noncomputable def assertMsgMayPanicV2 (msg : AssertKind)
    (overflowChecks : Bool) : Bool :=
  match msg with
  | .boundsCheck | .overflow .div | .overflow .rem
  | .divByZero | .remByZero => true
  | .overflow .add | .overflow .sub | .overflow .mul | .overflow .shl
  | .overflow .shr | .overflowNeg => overflowChecks
  | _ => false

/-- Whether call unwind edge `unwind` is admitted under `ps`: non-cleanup
edges reduce definitionally to `true` without inspecting `ps`, while
`.cleanup _` is admitted iff `ps = .unwind`. -/
@[reducible] noncomputable def callUnwindAllowedV2 (ps : PanicStrategy) :
    UnwindAction → Bool
  | .cleanup _ =>
    match ps with
    | .abort => false
    | .unwind => true
  | _ => true

/-- Profile v2 sysroot call admission, matching `callTargetAdmitted` except
permitting calls inside cleanup blocks and admitting `.cleanup _` unwind edges
under `PanicStrategy.unwind` (since pinned `core::num` primitives never
unwind). -/
noncomputable def sysrootCallTargetAdmittedV2 (body : Body)
    (calleeBody : Body) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction)
    (panicStrategy : PanicStrategy) : Bool :=
  (callUnwindAllowedV2 panicStrategy unwind) &&
    (match target with
     | none => true
     | some tgt => Nat.blt tgt body.basicBlocks.length) &&
    dst.projection.isEmpty &&
    moveDefinitelyDisjoint args dst &&
    Nat.beq args.length calleeBody.argumentCount &&
    Nat.blt calleeBody.argumentCount calleeBody.locals.length &&
    (match getElem? body.locals dst.localId, getElem? calleeBody.locals 0 with
     | some dstTy, some retTy =>
       isSupportedScalarOrUnitTy dstTy && MirTy.beq dstTy retTy
     | _, _ => false) &&
    callArgsMatchBody body.locals args
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)

/-- Deallocate the stack allocations of a popped frame's locals
(`deallocateLocal` on every slot). -/
noncomputable def deallocateFrameLocalsV2 (mem : MemoryState) :
    List LocalSlot → Except FaultKind MemoryState
  | [] => .ok mem
  | slot :: rest =>
    match deallocateLocal mem slot with
    | .error k => .error k
    | .ok mem1 => deallocateFrameLocalsV2 mem1 rest

/-- Single-frame panic/unwind dispatch in Profile v2 (`evalTerminatorV2`).
Under `hasLocalPanicHandler = true`, fails closed as `.fault .unsupported`.
Under `panicStrategy = .abort`, aborts on non-cleanup unwind actions and fails
closed on `.cleanup _`. Under `panicStrategy = .unwind`:
- `.cleanup tgt`: transfers control to cleanup block `tgt` (requiring
  `tgt` to be in bounds with `cleanup = true`);
- `.terminate`: aborts the process cleanly (`.done (.aborted callerMem)`);
- `.unreachable`: faults `.undefined` ("unwinding past a frame that does not
  allow unwinding");
- `.continue_`: deallocates the exiting root frame's stack locals and completes
  with `.done (.unwound _)` carrying post-mutation caller memory and live heap
  allocations. -/
noncomputable def evalSingleFrameUnwindPanicV2 (body : Body)
    (frame : FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (panicStrategy : PanicStrategy) (unwind : UnwindAction)
    (hasLocalPanicHandler : Bool) : StepResult State TerminalOut :=
  if hasLocalPanicHandler then
    .fault .unsupported
  else
    match panicStrategy, unwind with
    | .abort, .continue_ | .abort, .unreachable | .abort, .terminate =>
      .done (.aborted (extractCallerMemory callerMem mem))
    | .abort, .cleanup _ => .fault .unsupported
    | .unwind, .cleanup tgt =>
      match getElem? body.basicBlocks tgt with
      | some tgtBb =>
        if tgtBb.cleanup then
          jumpToBlock frame mem callerMem tgt
        else
          .fault .unsupported
      | none => .fault .unsupported
    | .unwind, .terminate =>
      .done (.aborted (extractCallerMemory callerMem mem))
    | .unwind, .unreachable =>
      .fault .undefined
    | .unwind, .continue_ =>
      match deallocateFrameLocalsV2 mem frame.locals with
      | .error k => .fault k
      | .ok mem1 =>
        .done (.unwound (extractReturnMemoryV2 callerMem mem1 []))

/-- Evaluate a basic block's `TerminatorKind` in Profile v2.

`.return_` faults with `.undefined` unless every returned reference is
valid, belongs to caller memory, and has `&mut` spans disjoint from the other
returned spans. A returned value is "produced", so it must be valid
(`src/behavior-considered-undefined.md:69-73`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`):

> "* Producing an [invalid value][invalid-values]. "Producing" a value happens
>   any time a value is assigned to or read from a place, passed to a
>   function/primitive operation or returned from a function/primitive
>   operation."

Returned references are also considered live for the aliasing rules (lines
44-45 there). Popping the frame deallocates the callee's locals
(`compiler/rustc_const_eval/src/interpret/stack.rs:442-453`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), so a reference into callee stack
memory would dangle (`refsStayInCallerMem`). Conservative divergence: a
reference to a zero-sized callee local never dangles in Rust, but Lean rejects
it.
Heap buffers that the call created and did not free stay visible to the
caller (`extractReturnMemoryV2`).

`.assert` continues when the condition matches `expected`. Otherwise the
terminator "initiates a panic"
(`compiler/rustc_middle/src/mir/syntax.rs:853-854`). The
`MisalignedPointerDereference` and `NullPointerDereference` asserts are
inserted by the `-Zub-checks` passes
(`compiler/rustc_mir_transform/src/check_pointers.rs:24-42`) in front of
pointer dereferences. In `rustc` / Miri,
`AssertKind::MisalignedPointerDereference` and
`AssertKind::NullPointerDereference` invoke defined non-unwinding panic lang
items rather than raising UB directly, so they fail closed as
`.fault .unsupported` (never `.fault .undefined`) while panic lang-item shims
remain unmodeled. The other failed asserts are panics
(`evalSingleFrameUnwindPanicV2`), except optional overflow checks without
`overflowChecks`, which stay `.fault .unsupported` (`assertMsgMayPanicV2`).

A returning `.coreCall op args dst (some target) unwind` validates that `dst`
is unprojected, its operands are admitted by `coreCallOperandsAdmittedV2`
(`.fault .unsupported` otherwise), and `dst` is typed in `body.locals` and live
in `locals1` after evaluating `args` (`none => .fault .unsupported`,
`some .dead => .fault .undefined`, matching `evalCallV2`, so a dead destination
faults UB rather than aborting cleanly). When `execCoreCallOpWithMemOutcome`
reports `.panicked` (a safe unconditional `core`/`alloc` contract panic, such
as an out-of-bounds slice or array range or `Vec` index, `split_at` past
length, `Option::unwrap` on `None`, or `Vec` capacity overflow), it delegates
to `evalSingleFrameUnwindPanicV2`.

Diverging `.coreCall .panicAbort args dst none unwind` validates `dst`
(`MirTy.never` with a live local slot in `frame.locals`), evaluates `args` via
`evalArgOperandsV2` (`validatePanicAbortArgs`), and delegates to
`evalSingleFrameUnwindPanicV2`. In
`vendor/lean-miri/Miri/Interpreter/Call.lean:670` and `Place.lean:80-86`,
`evalCallTerminator` evaluates `dest` via `localToPlace`, which does not check
slot liveness on sized locals (`MirTy.never` is sized `⟨0, 0⟩`), and a
diverging call never writes `destPlace`, so Miri aborts rather than raising UB
on a `.dead` destination. Rejecting `none` or `some .dead` on `dst` as
`.fault .unsupported` here is stricter than Miri and fail-closed (`rustc` never
emits a dead destination on a call).

`.sysrootCall` executes `sysrootNumBody op` atomically, which is equivalent to
pushing and returning a frame because `sysrootNumBody` has no memory effects
and `callTargetAdmitted` requires unprojected arguments and destination.
Arguments are evaluated left-to-right before writing the destination, matching
`rustc`; unchecked arithmetic overflow faults `.undefined`, and diverging
(`target = none`) or `-Cpanic=abort` cleanup calls fault `.unsupported`. -/
noncomputable def evalTerminatorV2 (body : Body) (bb : BasicBlock)
    (frame : FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (panicStrategy : PanicStrategy := .unwind)
    (hasLocalPanicHandler : Bool := true)
    (overflowChecks : Bool := false) :
    StepResult State TerminalOut :=
  match bb.terminator with
  | .goto target => jumpToBlock frame mem callerMem target
  | .return_ =>
    if bb.cleanup then
      .fault .unsupported
    else
      match getElem? body.locals 0 with
      | none => .fault .unsupported
      | some retTy =>
        let retRes : Except FaultKind Val :=
          match getElem? frame.locals 0 with
          | some (.immediate (some v)) => .ok v
          | some (.immediate none) | some .dead | some (.partialTuple _)
          | some (.movedEnumDiscr _) => .error .undefined
          | some (.indirect mplace) =>
            match loadIndirectV2 mem retTy mplace with
            | .ok (some v) => .ok v
            | .ok none => .error .undefined
            | .error k => .error k
          | none => .error .unsupported
        match retRes with
        | .error k => .fault k
        | .ok retVal =>
          if hasEscapingRodataPtr callerMem mem retTy retVal then
            .fault .unsupported
          else if !refsStayInCallerMem callerMem retTy retVal ||
              !(if !tyHasDynV2 retTy then
                  refsValidInMem mem retTy retVal
                else
                  refsValidInMemWithVTables body.vtables mem retTy retVal) ||
              !spansPairwiseDisjoint
                (if !tyHasDynV2 retTy then
                  valueAccessSpans mem retTy retVal
                 else
                  valueAccessSpansWithVTables body.vtables mem retTy retVal) then
            .fault .undefined
          else
            .done (.returned
              ⟨retVal, extractReturnMemoryV2 callerMem mem frame.locals⟩)
  | .unreachable => .fault .undefined
  | .switchInt discr targets =>
    match evalPrimitiveOperandV2 body.locals frame.locals mem discr with
    | .error k => .fault k
    | .ok (discrVal, localsAfterDiscr, memAfterDiscr) =>
      let targetRes : Except FaultKind BasicBlockId :=
        match discrVal with
        | .scalar sv =>
          evalSwitchBranches sv.width sv.bits targets.otherwise targets.branches
        | .bool b =>
          evalBoolSwitchBranches b targets.otherwise targets.branches
        | .char c =>
          evalCharSwitchBranches c targets.otherwise targets.branches
        | _ =>
          match targets.branches with
          | [] => .ok targets.otherwise
          | _ :: _ => .error .unsupported
      match targetRes with
      | .error k => .fault k
      | .ok target =>
        jumpToBlock { frame with locals := localsAfterDiscr } memAfterDiscr
          callerMem target
  | .assert cond expected msg target unwind =>
    match evalPrimitiveOperandV2 body.locals frame.locals mem cond with
    | .error k => .fault k
    | .ok (condVal, locals1, mem1) =>
      match condVal with
      | .bool b =>
        if b == expected then
          jumpToBlock { frame with locals := locals1 } mem1 callerMem target
        else if assertMsgMayPanicV2 msg overflowChecks then
          evalSingleFrameUnwindPanicV2 body { frame with locals := locals1 }
            mem1 callerMem panicStrategy unwind hasLocalPanicHandler
        else
          .fault .unsupported
      | _ => .fault .unsupported
  | .coreCall op args dst (some target) unwind =>
    if !dst.projection.isEmpty ||
        !coreCallOperandsAdmittedV2 frame.locals op args dst then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId with
      | none => .fault .unsupported
      | some dstTy =>
        match evalArgOperandsV2 body.locals frame.locals mem args with
        | .error k => .fault k
        | .ok (typedArgs, locals1, mem1) =>
          match getElem? locals1 dst.localId with
          | none => .fault .unsupported
          | some .dead => .fault .undefined
          | some _ =>
            match (match op with
              | .memSizeOfVal _ | .memAlignOfVal _
              | .optionUnwrap _ | .tryBranchOption _ | .ptrReadUnaligned _ _
              | .neonLd1 _ =>
                execCoreCallOpInBodyOutcome body mem1 op typedArgs dstTy
              | _ =>
                execCoreCallOpWithMemOutcome mem1 op typedArgs dstTy) with
            | .fault k => .fault k
            | .panicked =>
              evalSingleFrameUnwindPanicV2 body { frame with locals := locals1 }
                mem1 callerMem panicStrategy unwind hasLocalPanicHandler
            | .ok resVal mem2 =>
              match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
              | .error k => .fault k
              | .ok (locals2, mem3) =>
                jumpToBlock { frame with locals := locals2 } mem3 callerMem
                  target
  | .coreCall .panicAbort args dst none unwind =>
    if !dst.projection.isEmpty then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId,
          getElem? frame.locals dst.localId with
      | some .never, some (.immediate _)
      | some .never, some (.indirect _) =>
        match evalArgOperandsV2 body.locals frame.locals mem args with
        | .error k => .fault k
        | .ok (typedArgs, locals1, mem1) =>
          match validatePanicAbortArgs mem1 typedArgs with
          | .error k => .fault k
          | .ok () =>
            evalSingleFrameUnwindPanicV2 body { frame with locals := locals1 }
              mem1 callerMem panicStrategy unwind hasLocalPanicHandler
      | _, _ => .fault .unsupported
  | .drop place target _ =>
    -- A `Drop` of a type without drop glue is a no-op upstream ("After drop
    -- elaboration: `Drop` terminators are a complete nop for types that have
    -- no drop glue."), and `rustc`'s `eval_terminator` jumps straight to
    -- `target` ("This is the branch we enter if and only if the dropped type
    -- has no drop glue whatsoever. ... we do nothing here."). For other types
    -- it runs the drop glue ("`Drop` terminators behave exactly like a call
    -- to `core::mem::drop_glue` with a reference to the given place"), which
    -- `dropGlueV2` models (`compiler/rustc_middle/src/mir/syntax.rs:744-746`,
    -- `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). In both
    -- cases, as with `Operand.move`, Profile v2 then conservatively
    -- deinitializes the dropped place, which can only make later reads fault.
    --
    -- Drop elaboration never leaves a `Drop` on a place that may be
    -- uninitialized: `ElaborateDropsCtxt::drop_style` returns
    -- `(false, _, _) => DropStyle::Dead` for a place that is not maybe-init,
    -- and `elaborate_drop` replaces that `Drop` with a `Goto`; a maybe-init,
    -- maybe-uninit place is guarded by a drop flag
    -- (`compiler/rustc_mir_transform/src/elaborate_drops.rs:187-192` and
    -- `compiler/rustc_mir_transform/src/elaborate_drops.rs:500-506`, same
    -- pin). Dropping an uninitialized value with drop glue therefore cannot
    -- happen in captured MIR and faults with `.unsupported` instead of
    -- silently succeeding.
    --
    -- The admitted places are an unprojected local of a supported local type
    -- (`isSupportedV2LocalTy`, which bounds the owned types `dropGlueV2` can
    -- reach); for types with drop glue, `(*r)` and `(*r).f..` with
    -- `r : &mut T` (the drop half of `*r = new` and `(*r).f = new`): through
    -- the handle readers for `r : &mut Vec<T>` or `r : &mut Box<P>`, and
    -- otherwise `dropProjectedV2`, as are a field `t.i` of a tuple local, whose
    -- value is moved out as by `Operand.move` before its drop glue runs, and
    -- field and element places of a local (`s.f[i]`), dropped in place in the
    -- local's stack allocation. Every other place faults with `.unsupported`.
    match place.projection with
    | [] =>
      match getElem? body.locals place.localId,
          getElem? frame.locals place.localId with
      | some ty, some (.immediate optVal) =>
        if !isSupportedV2LocalTy ty then
          .fault .unsupported
        else
          let glueRes : Except FaultKind MemoryState :=
            if !tyNeedsDropV2 ty then
              .ok mem
            else
              match optVal with
              | none => .error .unsupported
              | some v => dropGlueV2 mem ty v
          match glueRes with
          | .error k => .fault k
          | .ok mem1 =>
            match setElem? frame.locals place.localId (liveUninitSlot ty) with
            | some locals1 =>
              jumpToBlock { frame with locals := locals1 } mem1 callerMem
                target
            | none => .fault .unsupported
      | some ty, some (.indirect mplace) =>
        if !isSupportedV2LocalTy ty then
          .fault .unsupported
        else
          let glueRes : Except FaultKind MemoryState :=
            if !tyNeedsDropV2 ty then
              .ok mem
            else
              match loadIndirectV2 mem ty mplace with
              | .error k => .error k
              | .ok none => .error .unsupported
              | .ok (some v) => dropGlueV2 mem ty v
          match glueRes with
          | .error k => .fault k
          | .ok mem1 =>
            match deinitIndirectV2 mem1 ty mplace with
            | .ok mem2 => jumpToBlock frame mem2 callerMem target
            | .error k => .fault k
      | _, _ => .fault .unsupported
    | [.deref] =>
      if !isDropHandleRefV2 body.locals place.localId then
        match dropProjectedV2 body.locals frame.locals mem place with
        | .ok (locals1, mem1) =>
          jumpToBlock { frame with locals := locals1 } mem1 callerMem target
        | .error k => .fault k
      else
      match getElem? body.locals place.localId,
          getElem? frame.locals place.localId with
      | some (.ref .mut pt), some slot =>
        -- Only `Vec` and `Box` pointees reach this arm (`isDropHandleRefV2`);
        -- any other pointee would fault with `.unsupported` (`handleRes`).
        -- The reference's own type was admitted with the body
        -- (`isSupportedV2LocalTy`), and `readVecFromRef`/`readBoxFromRef`
        -- check the element or pointee type again.
        let ptrRes : Except FaultKind (Option Val) :=
          match slot with
          | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
          | .immediate optVal => .ok optVal
          | .indirect mplace => loadIndirectV2 mem (.ref .mut pt) mplace
        match ptrRes with
        | .error k => .fault k
        | .ok (some (.ptr selfPtr)) =>
          let handleRes : Except FaultKind Val :=
            match pt with
            | .vec elem =>
              match readVecFromRef mem true elem selfPtr with
              | .error k => .error k
              | .ok v => .ok v.toVal
            | .box pointee =>
              match readBoxFromRef mem true pointee selfPtr with
              | .error k => .error k
              | .ok b => .ok (.boxPtr b.ptr b.len)
            | _ => .error .unsupported
          match handleRes, selfPtr.allocId with
          | .error k, _ => .fault k
          | _, none => .fault .undefined
          | .ok v, some aid =>
            match dropGlueV2 mem pt v with
            | .error k => .fault k
            | .ok mem1 =>
              match deinitIndirectV2 mem1 pt
                  ⟨aid, selfPtr.offsetBytes.toNat⟩ with
              | .ok mem2 => jumpToBlock frame mem2 callerMem target
              | .error k => .fault k
        | .ok _ => .fault .undefined
      | _, _ => .fault .unsupported
    | _ =>
      match dropProjectedV2 body.locals frame.locals mem place with
      | .ok (locals1, mem1) =>
        jumpToBlock { frame with locals := locals1 } mem1 callerMem target
      | .error k => .fault k
  | .sysrootCall op args dst (some target) unwind =>
    if !sysrootCallTargetAdmittedV2 body (sysrootNumBody op) args dst
        (some target) unwind panicStrategy then
      .fault .unsupported
    else
      let expectedTy : MirTy := .int op.width op.signed
      match evalArgOperandsV2 body.locals frame.locals mem args with
      | .error k => .fault k
      | .ok (typedArgs, locals1, mem1) =>
        match typedArgs with
        | [(_, v1), (_, v2)] =>
          match evalBinOp (sysrootNumBinOp op.kind) v1 v2 with
          | .error k => .fault k
          | .ok resVal =>
            match writePlaceV2 body.locals locals1 mem1 dst expectedTy
                resVal with
            | .error k => .fault k
            | .ok (locals2, mem2) =>
              jumpToBlock { frame with locals := locals2 } mem2 callerMem
                target
        | _ => .fault .unsupported
  | .unwindResume =>
    if !bb.cleanup || hasLocalPanicHandler then
      .fault .unsupported
    else
      match panicStrategy with
      | .abort => .fault .unsupported
      | .unwind =>
        match deallocateFrameLocalsV2 mem frame.locals with
        | .error k => .fault k
        | .ok mem1 =>
          .done (.unwound (extractReturnMemoryV2 callerMem mem1 []))
  | .coreCall _ _ _ none _ | .sysrootCall _ _ _ none _
  | .call _ _ _ _ _ | .callNe _ _ _ _ _
  | .callVia _ _ _ _ _ _ | .vtableCall _ _ _ _ _ _
  | .callIndirect _ _ _ _ _ _ | .osSync _ _ _ _ _ | .unsupported =>
    .fault .unsupported

/-- Whether a function calling-convention ABI is admitted for execution in
Profile v2 / v3 (`ExternAbi::Rust`, non-unwinding `ExternAbi::C`, and
non-unwinding Linux `ExternAbi::System`). Unwinding foreign ABIs
(`C-unwind`, `system-unwind`) remain fail-closed until cross-ABI unwinding is
modeled. -/
noncomputable def abiAdmittedV2 : AbiKind → Bool
  | .rust => true
  | .c false => true
  | .system false => true
  | .c true => false
  | .system true => false

/-- Static admission of a callee body for a Profile v2 intra-crate call:
the per-body checks of `initStateV2` (non-empty blocks, in-bounds argument
count and storage annotations, well-typed `Discriminant` and `Cast`
destinations and `Assert` conditions, and supported local types) and the
reference/raw-pointer separation, `.fakeAddressOf` discipline, and rules for
return types and parameters of `Trusted.MirSemantics.BodyStaticAdmittedV2`
(`bodyMixesRefsAndRawPtrsV2`, `bodyFakeAddressOfValidV2`,
`bodyReturnsNestedRefV2`, `bodyTakesPtrInCellV2`), and well-formed
self-recursive struct types
(`recTyWfV2`), so every frame on the stack satisfies the same static
invariants as an entry body.

The callee may be either safe (`isUnsafe = false`) or `unsafe`
(`isUnsafe = true`). Executing the callee's body inside the caller's run
catches every modeled UB the callee reaches on the caller's arguments, while
`Trusted.MirSemantics.ProgramVerifiedV2` and `Trusted.Framework.MirProfileV2`
additionally enforce `Trusted.MirSemantics.CallSiteSafetyV2` at every reachable
frame push to an `unsafe fn` callee so the caller must discharge the callee's
declared `SpecsV2.safety` (or structured `VerifiedEntry.contract.safetyPre`)
precondition on the evaluated call-site arguments and memory. -/
noncomputable def bodyCallAdmittedV2 (callee : Body) : Bool :=
  !callee.isExternal &&
    abiAdmittedV2 callee.abi &&
    !callee.basicBlocks.isEmpty &&
    Nat.blt callee.argumentCount callee.locals.length &&
    storageAnnotationsInBounds callee &&
    discriminantTypesValidV2 callee &&
    castTypesValid callee &&
    assertConditionTypesValid callee &&
    bodyIteratorsOpaqueV2 callee &&
    callee.locals.all isSupportedV2LocalTy &&
    !bodyMixesRefsAndRawPtrsV2 callee &&
    bodyFakeAddressOfValidV2 callee &&
    !(bodyReturnsNestedRefV2 callee || bodyTakesPtrInCellV2 callee) &&
    callee.locals.all (recTyWfV2 none)

/-- Lift a single-frame `StepResult` onto an ambient `callers` tail stack.
When `callers = []`, return `res` directly so single-frame steps reduce
definitionally to the underlying statement or terminator transition. -/
noncomputable def attachCallers (callers : List FrameState)
    (res : StepResult State TerminalOut) : StepResult State TerminalOut :=
  match callers with
  | [] => res
  | _ :: _ =>
    match res with
    | .step s' => .step { s' with frames := s'.frames ++ callers }
    | .done out => .done out
    | .fault k => .fault k

/-- Check that `calleeBody` is call-admitted and its vtable table agrees with
`p.vtables`. Reduces to `bodyCallAdmittedV2 calleeBody` when both vtable
tables are empty. -/
noncomputable def bodyCallAdmittedWithProgramV2 (p : Program)
    (calleeBody : Body) : Bool :=
  bodyCallAdmittedV2 calleeBody &&
    ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables)
/-- Evaluate a direct intra-crate call `callee(args) -> dst` (and the
`eq` call of `TerminatorKind.callNe`) in Profile v2. Only the structured
stub model can request a signature-only frame.
Both checks use the same evaluation of arguments, moves, destinations,
and return targets, matching the `Call` case
of `eval_terminator` in `compiler/rustc_const_eval/src/interpret/step.rs`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "self.eval_callee_and_args(terminator, func, args, &destination)?;"
> "let destination = self.eval_place(destination)?;"
> "self.init_fn_call("

- The call must return (`target = some _`) without a cleanup unwind edge,
  and `dst` must be an unprojected local whose type is the callee's return
  type `locals[0]`.
- The `move` arguments and `dst` must be unprojected, pairwise distinct
  locals (`moveDefinitelyDisjoint`, upstream's `move_definitely_disjoint`
  plus Profile v1's ban on projected moved places), and none of them may
  already live in memory (`callInPlaceArgsV2`, `localIsIndirectV2`), as in
  Profile v1's `evalCallArg` and `evalCallTerminator`. Even for disjoint
  arguments, upstream passes a moved `.indirect` local in place and protects
  it, and protects an `.indirect` destination, for the duration of the call
  (`protectArgument` in `Miri.Interpreter.Call`), so a callee write through
  a raw pointer to either is UB. Profile v2 does not model in-place passing
  or protectors and fails closed (`.unsupported`), also for an `.indirect`
  copied argument when the call moves an argument. Profile v1 also rejects
  a partially moved tuple (`.partialTuple`) destination, but only because
  Profile v1 never creates one; here the return overwrites the whole local
  (`writePlaceV2`), as an assignment does, which is well defined upstream.
- The callee must pass the model-pinned admission check `admitCallee`.
- The arguments are evaluated left to right (`evalArgOperandsV2`, moving out
  of moved caller locals). Then `dst` must be live (`.undefined` otherwise),
  as `eval_place` of a dead local is UB even if the callee never returns.
- The arguments must match the callee's parameter types statically and by
  value, and, as at entry (`initStateV2`), every reference argument must be
  valid and mutable references must not overlap (`.undefined` otherwise).
- The callee frame starts at block 0 with locals initialized like an entry
  frame (`initLocalsLoop`) and records the return place `dst` and
  continuation `target` (`retDst?`/`retTarget?`). The caller frame keeps its
  location at the call terminator, from which `evalReturnToCallerV2` reads
  whether to negate the result (`.callNe`). -/
noncomputable def evalCallWithV2 (admitCallee : Program → Body → Bool)
    (p : Program) (body : Body) (frame : FrameState)
    (callers : List FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (callee : DefId) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult State TerminalOut :=
  match target with
  | none => .fault .unsupported
  | some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !moveDefinitelyDisjoint args dst then
      .fault .unsupported
    else if callInPlaceArgsV2 frame.locals args then
      .fault .unsupported
    else if localIsIndirectV2 frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId, getElem? p.bodies callee with
      | some dstTy, some calleeBody =>
        if !admitCallee p calleeBody then
          .fault .unsupported
        else
          let paramTys :=
            (calleeBody.locals.drop 1).take calleeBody.argumentCount
          match getElem? calleeBody.locals 0 with
          | none => .fault .unsupported
          | some retTy =>
            if !MirTy.beq retTy dstTy then
              .fault .unsupported
            else
              match evalArgOperandsV2 body.locals frame.locals mem args with
              | .error k => .fault k
              | .ok (typedArgs, locals1, mem1) =>
                match getElem? locals1 dst.localId with
                | none => .fault .unsupported
                | some .dead => .fault .undefined
                | some _ =>
                  let argVals := argValues typedArgs
                  if !typedArgsMatchV2 typedArgs paramTys ||
                      !checkArgsMatchV2 argVals paramTys then
                    .fault .unsupported
                  else if !(if !tyListHasDynV2 paramTys then
                              refsValidInMemList mem1 paramTys argVals
                            else
                              refsValidInMemListWithVTables p.vtables mem1 paramTys argVals) ||
                      !spansPairwiseDisjoint
                        (if !tyListHasDynV2 paramTys then
                          valueAccessSpansList mem1 paramTys argVals
                         else
                          valueAccessSpansListWithVTables p.vtables mem1 paramTys argVals) then
                    .fault (argsFaultV2 paramTys)
                  else
                    let calleeFrame : FrameState := {
                      defId := callee
                      blockIdx := 0
                      stmtIdx := 0
                      locals :=
                        initLocalsLoop calleeBody argVals 0 calleeBody.locals
                      retDst? := some dst
                      retTarget? := target
                    }
                    .step {
                      frames :=
                        calleeFrame :: { frame with locals := locals1 } :: callers
                      callerMem
                      mem := mem1
                    }
      | _, _ => .fault .unsupported

/-- Ordinary calls require a captured executable body. A signature alone
never permits stepping into an external implementation. -/
noncomputable def evalCallV2 (p : Program) (body : Body) (frame : FrameState)
    (callers : List FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (callee : DefId) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult State TerminalOut :=
  evalCallWithV2 bodyCallAdmittedWithProgramV2 p body frame callers mem
    callerMem callee args dst target unwind

/-- Look up virtual method entry `slotIdx` in `VTableDesc.methods` without
higher-order combinators. -/
noncomputable def findVTableMethodSlotV2 (slotIdx : Nat) :
    List VTableMethodEntry → Option VTableMethodEntry
  | [] => none
  | e :: rest =>
    if Nat.beq e.slotIdx slotIdx then some e else findVTableMethodSlotV2 slotIdx rest

/-- Static types only from an evaluated argument list. -/
noncomputable def argTypes : List (MirTy × Val) → List MirTy
  | [] => []
  | (t, _) :: rest => t :: argTypes rest

/-- Whether two Profile v2 types have equal computed `(size, alignLog2)`
layouts (returning `none` if either type lacks a layout). Used by
`fnPtrSigCheckV2` to distinguish guaranteed-UB ABI size/alignment mismatches
(`.undefined`) from same-layout cross-type punning (`.unsupported`). -/
noncomputable def layoutEqV2 (t₁ t₂ : MirTy) : Option Bool :=
  match layoutOfTyV2 t₁, layoutOfTyV2 t₂ with
  | some l₁, some l₂ =>
    some (Nat.beq l₁.size l₂.size && Nat.beq l₁.alignLog2 l₂.alignLog2)
  | _, _ => none

/-- Check elementwise layout agreement between call arguments `typedArgs` and
callee parameter types `paramTys`, returning `some false` on any arity or
size/alignment mismatch, `some true` when all layouts match, and `none` when a
layout cannot be computed. -/
noncomputable def argLayoutsMatchV2 :
    List (MirTy × Val) → List MirTy → Option Bool
  | [], [] => some true
  | (argTy, _) :: restArgs, paramTy :: restParams =>
    match layoutEqV2 argTy paramTy, argLayoutsMatchV2 restArgs restParams with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | _, _ => some false

/-- Signature compatibility check for indirect function-pointer calls
(`TerminatorKind.callIndirect`):
- Exact `MirTy` match on return type and all arguments: `.ok ()`.
- Arity mismatch or provable size/alignment layout mismatch between caller and
  callee return/parameter types: `.error .undefined` (matching Miri's
  `AbiMismatch` UB).
- Equal arity and matching layouts with distinct `MirTy`s (e.g. `u32` vs
  `i32`, where Miri may allow ABI-compatible punning): fail closed with
  `.error .unsupported`. -/
noncomputable def fnPtrSigCheckV2 (retTy dstTy : MirTy)
    (typedArgs : List (MirTy × Val)) (paramTys : List MirTy) :
    Except FaultKind Unit :=
  if MirTy.beq retTy dstTy && typedArgsMatchV2 typedArgs paramTys then
    .ok ()
  else
    match layoutEqV2 retTy dstTy, argLayoutsMatchV2 typedArgs paramTys with
    | some false, _ | _, some false => .error .undefined
    | _, _ => .error .unsupported

/-- ABI compatibility check for indirect function-pointer calls
(`TerminatorKind.callIndirect`):
- Equal admitted non-unwinding ABIs (`.rust`/`.rust`, `.c false`/`.c false`,
  `.system false`/`.system false`): `.ok ()`.
- Calling a non-unwinding `extern "C"` or `extern "system"` function through a
  `Rust`-ABI function pointer, or calling a `Rust`-ABI function through a
  non-unwinding `extern "C"` or `extern "system"` function pointer:
  `.error .undefined` (matching Miri's `AbiMismatch` UB).
- Cross-foreign `C` vs `system` (which alias on Linux x86-64 under Miri, so
  claiming UB would be unsound, while on Windows x86-32 they differ) and any
  unwinding foreign ABI (`.c true`, `.system true`): fail closed with
  `.error .unsupported`. -/
noncomputable def fnPtrAbiCheckV2 (callAbi calleeAbi : AbiKind) :
    Except FaultKind Unit :=
  match callAbi, calleeAbi with
  | .rust, .rust => .ok ()
  | .c false, .c false => .ok ()
  | .system false, .system false => .ok ()
  | .rust, .c false | .rust, .system false
  | .c false, .rust | .system false, .rust => .error .undefined
  | _, _ => .error .unsupported

/-- Evaluate an indirect function-pointer call `TerminatorKind.callIndirect`
in Profile v2. Evaluates `func` first, then `args` left to right (matching
`rustc_const_eval`'s `eval_callee_and_args`), verifies `dst` is live, resolves
`funcVal` against `p.bodies` (faulting `.undefined` on forged provenance-free
integer scalars, null pointers, or data-allocation pointers with `aid ≥ 1`;
failing closed with `.unsupported` on out-of-range body ids or unadmitted
callees), enforces calling-convention ABI compatibility (`fnPtrAbiCheckV2`) and
signature compatibility (`fnPtrSigCheckV2`), validates reference arguments and
borrow disjointness, and pushes the callee frame. -/
noncomputable def evalCallIndirectV2 (p : Program) (body : Body)
    (frame : FrameState) (callers : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) (abi : CallAbi) (func : Operand)
    (args : List Operand) (dst : Place) (target : Option BasicBlockId)
    (unwind : UnwindAction) :
    StepResult State TerminalOut :=
  match target with
  | none => .fault .unsupported
  | some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !abiAdmittedV2 abi.toAbiKind ||
        !dst.projection.isEmpty ||
        !moveDefinitelyDisjoint (func :: args) dst ||
        callInPlaceArgsV2 frame.locals (func :: args) ||
        localIsIndirectV2 frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId with
      | none => .fault .unsupported
      | some dstTy =>
        match evalOperandToSlotV2 body.locals frame.locals mem func with
        | .error k => .fault k
        | .ok (_, none, _, _) => .fault .undefined
        | .ok (.fnPtr _, some funcVal, locals0, mem0) =>
          match evalArgOperandsV2 body.locals locals0 mem0 args with
          | .error k => .fault k
          | .ok (typedArgs, locals1, mem1) =>
            match getElem? locals1 dst.localId with
            | none => .fault .unsupported
            | some .dead => .fault .undefined
            | some _ =>
              match funcVal with
              | .scalar _ => .fault .undefined
              | .ptr fp =>
                match fp.allocId with
                | none => .fault .undefined
                | some 0 =>
                  match fp.offsetBytes.toNat with
                  | 0 => .fault .undefined
                  | callee + 1 =>
                    match getElem? p.bodies callee with
                    | none => .fault .unsupported
                    | some calleeBody =>
                      if !bodyCallAdmittedWithProgramV2 p calleeBody then
                        .fault .unsupported
                      else
                        match fnPtrAbiCheckV2 abi.toAbiKind calleeBody.abi with
                        | .error k => .fault k
                        | .ok () =>
                          let paramTys :=
                            (calleeBody.locals.drop 1).take calleeBody.argumentCount
                          match getElem? calleeBody.locals 0 with
                          | none => .fault .unsupported
                          | some retTy =>
                            match fnPtrSigCheckV2 retTy dstTy typedArgs paramTys with
                            | .error k => .fault k
                            | .ok () =>
                              let argVals := argValues typedArgs
                              if !checkArgsMatchV2 argVals paramTys then
                                .fault .unsupported
                              else if !(if !tyListHasDynV2 paramTys then
                                          refsValidInMemList mem1 paramTys argVals
                                        else
                                          refsValidInMemListWithVTables p.vtables mem1 paramTys argVals) ||
                                  !spansPairwiseDisjoint
                                    (if !tyListHasDynV2 paramTys then
                                      valueAccessSpansList mem1 paramTys argVals
                                     else
                                      valueAccessSpansListWithVTables p.vtables mem1 paramTys argVals) then
                                .fault (argsFaultV2 paramTys)
                              else
                                let calleeFrame : FrameState := {
                                  defId := callee
                                  blockIdx := 0
                                  stmtIdx := 0
                                  locals :=
                                    initLocalsLoop calleeBody argVals 0 calleeBody.locals
                                  retDst? := some dst
                                  retTarget? := target
                                }
                                .step {
                                  frames :=
                                    calleeFrame :: { frame with locals := locals1 } :: callers
                                  callerMem
                                  mem := mem1
                                }
                | some _ => .fault .undefined
              | _ => .fault .unsupported
        | .ok (_, some _, _, _) => .fault .unsupported

/-- Evaluate a virtual trait-object method dispatch `TerminatorKind.vtableCall`
in Profile v2 against `p.vtables`. Validates the caller `&dyn`/`&mut dyn`
receiver and remaining arguments, enforces `vt.traitId == traitId`, enforces
shared-receiver mutability discipline (`entry.requiresMut → recvMut = .mut`),
unpacks `.dynPtr recvPtr vtId` to `.ptr recvPtr` at the concrete callee
receiver type, validates the concrete callee arguments, and pushes the
resolved concrete body frame onto the stack.

Corresponds to `rustc_const_eval`'s `InstanceKind::Virtual` dispatch and
vtable trait-identity UB checks (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

- `compiler/rustc_const_eval/src/interpret/traits.rs#L65-L103`
  (`check_vtable_for_type`):
  > "Check that the given vtable trait is valid for a pointer/reference/place
  > with the given expected trait type."
  > (Rewrapped here.)
  > `if a_pred != b_pred { throw_ub!(InvalidVTableTrait { vtable_dyn_type, expected_dyn_type }); }`
- `compiler/rustc_const_eval/src/interpret/call.rs#L695-L750`
  (`InstanceKind::Virtual(def_id, idx)`):
  > `let dyn_ty = self.get_ptr_vtable_ty(vptr, Some(receiver_trait))?;`
  > `let vtable_entries = self.vtable_entries(receiver_trait.principal(), dyn_ty);`
  > `let Some(ty::VtblEntry::Method(fn_inst)) = vtable_entries.get(idx).copied() else {`
  > `    throw_ub_format!("`dyn` call trying to call something that is not a method");`
  > `};`

`slotIdx` matches `idx` directly against `tcx.vtable_entries(trait_ref)`
(including the three leading `COMMON_VTABLE_ENTRIES`: `MetadataDropInPlace`,
`MetadataSize`, `MetadataAlign` in
`compiler/rustc_middle/src/ty/vtable.rs#L45-L51`). -/
noncomputable def evalVtableCallV2 (p : Program) (body : Body) (frame : FrameState)
    (callers : List FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (traitId slotIdx : Nat) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult State TerminalOut :=
  match target with
  | none => .fault .unsupported
  | some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !moveDefinitelyDisjoint args dst then
      .fault .unsupported
    else if callInPlaceArgsV2 frame.locals args then
      .fault .unsupported
    else if localIsIndirectV2 frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId with
      | none => .fault .unsupported
      | some dstTy =>
        match evalArgOperandsV2 body.locals frame.locals mem args with
        | .error k => .fault k
        | .ok (typedArgs, locals1, mem1) =>
          match getElem? locals1 dst.localId with
          | none => .fault .unsupported
          | some .dead => .fault .undefined
          | some _ =>
            match typedArgs with
            | (.ref recvMut (.dynTrait argTid), recvVal) :: restTypedArgs =>
              if !Nat.beq argTid traitId then
                .fault .unsupported
              else
                match recvVal with
                | .dynPtr recvPtr vtId =>
                  let allArgTys := argTypes typedArgs
                  let allArgVals := argValues typedArgs
                  if !refsValidInMemListWithVTables p.vtables mem1 allArgTys allArgVals ||
                      !spansPairwiseDisjoint
                        (valueAccessSpansListWithVTables p.vtables mem1 allArgTys allArgVals) then
                    .fault (argsFaultV2 allArgTys)
                  else
                    match getElem? p.vtables vtId with
                    | none => .fault .undefined
                    | some vt =>
                      if !Nat.beq vt.traitId traitId then
                        .fault .undefined
                      else
                        match findVTableMethodSlotV2 slotIdx vt.methods with
                        | none => .fault .undefined
                        | some entry =>
                          if entry.requiresMut && !Mutability.beq recvMut .mut then
                            .fault .undefined
                          else
                            match getElem? p.bodies entry.callee with
                            | none => .fault .unsupported
                            | some calleeBody =>
                              if !bodyCallAdmittedWithProgramV2 p calleeBody then
                                .fault .unsupported
                              else
                                match getElem? calleeBody.locals 0 with
                                | none => .fault .unsupported
                                | some retTy =>
                                  if !MirTy.beq retTy dstTy then
                                    .fault .unsupported
                                  else
                                    let calleeParamTys :=
                                      (calleeBody.locals.drop 1).take calleeBody.argumentCount
                                    let recvExpectedMut : Mutability :=
                                      if entry.requiresMut then .mut else .shared
                                    let calleeRecvTy : MirTy :=
                                      .ref recvExpectedMut vt.concreteTy
                                    let restArgVals := argValues restTypedArgs
                                    let calleeTypedArgs :=
                                      (calleeRecvTy, .ptr recvPtr) :: restTypedArgs
                                    let calleeArgVals := .ptr recvPtr :: restArgVals
                                    if !Nat.beq calleeBody.argumentCount (restArgVals.length + 1) ||
                                        !typedArgsMatchV2 calleeTypedArgs calleeParamTys ||
                                        !checkArgsMatchV2 calleeArgVals calleeParamTys then
                                      .fault .unsupported
                                    else if !(if !tyListHasDynV2 calleeParamTys then
                                                refsValidInMemList mem1 calleeParamTys calleeArgVals
                                               else
                                                refsValidInMemListWithVTables p.vtables mem1 calleeParamTys calleeArgVals) ||
                                        !spansPairwiseDisjoint
                                          (if !tyListHasDynV2 calleeParamTys then
                                            valueAccessSpansList mem1 calleeParamTys calleeArgVals
                                           else
                                            valueAccessSpansListWithVTables p.vtables mem1 calleeParamTys calleeArgVals) then
                                      .fault (argsFaultV2 calleeParamTys)
                                    else
                                      let calleeFrame : FrameState := {
                                        defId := entry.callee
                                        blockIdx := 0
                                        stmtIdx := 0
                                        locals :=
                                          initLocalsLoop calleeBody calleeArgVals 0 calleeBody.locals
                                        retDst? := some dst
                                        retTarget? := target
                                      }
                                      .step {
                                        frames :=
                                          calleeFrame :: { frame with locals := locals1 } :: callers
                                        callerMem
                                        mem := mem1
                                      }
                | _ => .fault .undefined
            | _ => .fault .unsupported

/-- The `&A` values that the evaluated `&&A` arguments `args` of a
`CallVia.refPartialEq` call point to, as `core`'s forwarding body reads them
with `*self` and `*other` (`TerminatorKind.callVia`). Each argument must be a
shared reference to a shared reference, and the loaded inner reference must
be initialized (`.undefined` otherwise). -/
noncomputable def derefSharedRefArgsV2 (mem : MemoryState) :
    List (MirTy × Val) → Except FaultKind (List (MirTy × Val))
  | [] => .ok []
  | (.ref .shared (.ref .shared pt), .ptr p) :: rest =>
    match p.allocId with
    | none => .error .undefined
    | some aid =>
      match loadIndirectV2 mem (.ref .shared pt) ⟨aid, p.offsetBytes.toNat⟩
      with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some inner) =>
        match derefSharedRefArgsV2 mem rest with
        | .error k => .error k
        | .ok vs => .ok ((.ref .shared pt, inner) :: vs)
  | _ :: _ => .error .unsupported

/-- Enter the captured callee `calleeBody` (`callee`) with the evaluated
arguments `typedArgs`, as the tail of `evalCallV2` does: the arguments must
match the callee's parameter types statically and by value, every reference
argument must be valid and mutable references must not overlap
(`.undefined` otherwise), and the callee frame starts at block 0, recording
the return place `dst` and continuation `target`. -/
noncomputable def enterCalleeV2 (frame : FrameState)
    (callers : List FrameState) (callerMem : CallerMemory) (callee : DefId)
    (calleeBody : Body) (typedArgs : List (MirTy × Val))
    (locals1 : List LocalSlot) (mem1 : MemoryState) (dst : Place)
    (target : Option BasicBlockId) : StepResult State TerminalOut :=
  let paramTys := (calleeBody.locals.drop 1).take calleeBody.argumentCount
  let argVals := argValues typedArgs
  if !typedArgsMatchV2 typedArgs paramTys ||
      !checkArgsMatchV2 argVals paramTys then
    .fault .unsupported
  else if !refsValidInMemList mem1 paramTys argVals ||
      !spansPairwiseDisjoint (refAccessSpansList paramTys argVals) then
    .fault (argsFaultV2 paramTys)
  else
    let calleeFrame : FrameState := {
      defId := callee
      blockIdx := 0
      stmtIdx := 0
      locals := initLocalsLoop calleeBody argVals 0 calleeBody.locals
      retDst? := some dst
      retTarget? := target
    }
    .step {
      frames := calleeFrame :: { frame with locals := locals1 } :: callers
      callerMem
      mem := mem1
    }

/-- `ty` is `Option<Ordering>`, the return type of `PartialOrd::partial_cmp`,
which `rustc` lays out as a payload enum (`adtOptionShapeV2`). -/
noncomputable def isOptionOrderingTyV2 : MirTy → Bool
  | .adtEnum _ vs => adtOptionShapeV2 .ordering vs
  | _ => false

/-- The `bool` that `PartialOrd`'s provided `lt`, `le`, `gt`, or `ge`
(`CallVia.partialOrd greater orEqual`) returns for the `Option<Ordering>`
`partial_cmp` returned, as `self.partial_cmp(other).is_some_and(Ordering::is_*)`
computes it: `None` (variant 0) gives `false`, and `Some(o)` (variant 1)
gives `!greater` for `Less`, `orEqual` for `Equal`, and `greater` for
`Greater`. Any other value is `.unsupported`. -/
noncomputable def partialOrdResultV2 (greater orEqual : Bool) :
    Val → Except FaultKind Val
  | .adtVal 0 (.tuple []) => .ok (.bool false)
  | .adtVal 1 (.tuple [.ordering .less]) => .ok (.bool !greater)
  | .adtVal 1 (.tuple [.ordering .equal]) => .ok (.bool orEqual)
  | .adtVal 1 (.tuple [.ordering .greater]) => .ok (.bool greater)
  | _ => .error .unsupported

/-- A capture-free closure has no fields and alignment one. FnOnce may
take it by value. The shim for Fn or FnMut borrows its empty environment.
This uses an aligned non-null zero-sized pointer. No byte in a caller
allocation is part of that borrow.

rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/ptr/mod.rs:221:
> Forge an allocation of size zero at any sufficiently aligned non-null address.

See also compiler/rustc_mir_transform/src/shim.rs:99-109 at that pin and
the resolution checks in `closures::resolve_adapter`. -/
noncomputable def emptyCallbackReceiverTb (envTy param : MirTy) : Option Val :=
  match envTy with
  | .struct_ l [] =>
    if !Nat.beq l.size 0 || !Nat.beq l.alignLog2 0 then Option.none
    else
      match param with
      | .ref _ t =>
        if MirTy.beq t envTy then Option.some (.ptr ⟨Option.none, 1, .isize⟩)
        else Option.none
      | _ => if MirTy.beq param envTy then Option.some (.tuple []) else Option.none
  | _ => Option.none

/-- "Some(t) => f(t)," and "None => default," after evaluating every
operand. library/core/src/option.rs:1221-1230 at rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. The header is a nonempty,
pointer-free struct with its checked Option layout. No argument owns
a heap buffer or needs a borrow retag. The u64 default and the empty
closure do not require dropping on the branch that skips them. The
callback takes the actual payload and returns directly to the caller. -/
noncomputable def selectOptionMapOrV2 (cb : Body) (dstTy : MirTy)
    (args : List (MirTy × Val)) :
    Except FaultKind (Val × Option (List (MirTy × Val))) :=
  match args, cb.locals with
  | [(ty, opt), (fallback, d), (env, .tuple [])], ret :: param :: input :: _ =>
    if !Nat.beq cb.argumentCount 2 || !MirTy.beq ret (.int .i64 false) ||
        !MirTy.beq ret dstTy || !MirTy.beq ret fallback ||
        !tbOptionData input || !tbOptionMatches input ty then .error .unsupported
    else if !checkValV2 opt ty || !checkValV2 d fallback || !checkValV2 (.tuple []) env then
      .error .undefined
    else
      match input, emptyCallbackReceiverTb env param, tbOptionPayload ty opt with
      | .struct_ _ _, Option.some receiver, .ok (Option.some x) =>
        .ok (d, Option.some [(param, receiver), (input, x)])
      | .struct_ _ _, Option.some _, .ok Option.none => .ok (d, Option.none)
      | _, _, .error k => .error k
      | _, _, _ => .error .unsupported
  | _, _ => .error .unsupported

/-- Evaluate map_or operands left to right. None finishes with the
ordinary destination write. Some prepares the two callback arguments. -/
noncomputable def prepareOptionMapOrV2 (body cb : Body) (frame : FrameState)
    (mem : MemoryState) (args : List Operand) (dst : Place) (dstTy : MirTy) :
    Except FaultKind (List LocalSlot × MemoryState × Option (List (MirTy × Val))) :=
  match evalArgOperandsV2 body.locals frame.locals mem args with
  | .error k => .error k
  | .ok (values, locals, m) =>
    match getElem? locals dst.localId with
    | Option.none => .error .unsupported
    | Option.some .dead => .error .undefined
    | Option.some _ =>
      match selectOptionMapOrV2 cb dstTy values with
      | .error k => .error k
      | .ok (_, Option.some typed) => .ok (locals, m, Option.some typed)
      | .ok (d, Option.none) =>
        match writePlaceV2 body.locals locals m dst dstTy d with
        | .error k => .error k
        | .ok (locals2, m2) => .ok (locals2, m2, Option.none)

/-- Evaluate `TerminatorKind.callVia via callee args dst target unwind` in
Profile v2: a call of a sysroot function whose body only prepares the
arguments of one call to the captured body `p.bodies[callee]` (`CallVia`),
executed as that call.

As in `evalCallV2`, the call must return without a cleanup unwind edge, the
moved arguments and `dst` must be pairwise distinct unprojected locals, no
argument may trigger unmodeled in-place passing (`callInPlaceArgsV2`), `dst`
must not be an indirect local (`localIsIndirectV2`), the callee must pass
`bodyCallAdmittedV2`, the arguments are evaluated left to right, and `dst`
must be live.

- `.refPartialEq negate`: there are two arguments, and the callee returns
  `bool`, as does `dst`. Entering
  `core`'s forwarding function checks its two `&&A` arguments as any call
  does (`refsValidInMemList` and `spansPairwiseDisjoint`, `.undefined`
  otherwise); its body then reads `*self` and `*other`
  (`derefSharedRefArgsV2`) and calls the callee with them
  (`enterCalleeV2`). `evalReturnToCallerV2` negates the result when
  `negate` holds. The forwarding frame itself has no other effect, so it is
  not materialized.
- `.boxClone pointee`: the callee returns `pointee`, a sized owned data type
  (`isOwnedDataTyV2`), and `dst` is a `Box<pointee>`. `Box::clone`'s frame
  entry checks its `&Box<pointee>` argument as any call does; its body
  borrows `&**self` (`readBoxFromRef`), allocates the box
  (`Box::new_uninit_in`: `allocHeapBuffer`, or a dangling pointer for a
  zero-sized `pointee`), and calls the callee with that borrow
  (`enterCalleeV2`). The new box is held in `dst` until the callee returns,
  when `evalReturnToCallerV2` writes the result into it
  (`storeBoxCloneResultV2`). `rustc` would hold it in `Box::clone`'s frame
  instead, and write it to `dst` on return; since `pointee` is owned data,
  the callee cannot reach `dst` through its argument, so it cannot tell the
  difference.
- `.partialOrd _ _`: there are two arguments, the callee returns
  `Option<Ordering>` (`isOptionOrderingTyV2`), and `dst` is a `bool`. The
  provided method passes its `&A` arguments unchanged to `partial_cmp`, so
  the callee is entered with them (`enterCalleeV2`, which checks them as the
  provided method's own frame entry would). `evalReturnToCallerV2` maps the
  result to a `bool` (`partialOrdResultV2`). The provided method's frame has
  no other effect, so it is not materialized. -/
noncomputable def evalCallViaV2 (p : Program) (body : Body) (frame : FrameState)
    (callers : List FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (via : CallVia) (callee : DefId) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult State TerminalOut :=
  match target with
  | none => .fault .unsupported
  | some exit =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !(moveDefinitelyDisjoint args dst) then
      .fault .unsupported
    else if callInPlaceArgsV2 frame.locals args then
      .fault .unsupported
    else if localIsIndirectV2 frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId, getElem? p.bodies callee with
      | some dstTy, some calleeBody =>
        if !bodyCallAdmittedWithProgramV2 p calleeBody then
          .fault .unsupported
        else
          match getElem? calleeBody.locals 0 with
          | none => .fault .unsupported
          | some retTy =>
            match via with
            | .optionMapOr =>
              match prepareOptionMapOrV2 body calleeBody frame mem args dst dstTy with
              | .error k => .fault k
              | .ok (locals, m, Option.none) =>
                let next := { frame with locals := locals, blockIdx := exit, stmtIdx := 0 }
                .step { frames := next :: callers, mem := m, callerMem := callerMem }
              | .ok (locals, m, Option.some typed) =>
                enterCalleeV2 frame callers callerMem callee calleeBody typed locals m dst target
            | .optionMap | .windowsAll | .mappedSum | .prefixCount => .fault .unsupported
            | .refPartialEq _ =>
              if !MirTy.beq retTy .bool || !MirTy.beq dstTy .bool ||
                  !Nat.beq args.length 2 then
                .fault .unsupported
              else
                match evalArgOperandsV2 body.locals frame.locals mem args with
                | .error k => .fault k
                | .ok (outerArgs, locals1, mem1) =>
                  match getElem? locals1 dst.localId with
                  | none => .fault .unsupported
                  | some .dead => .fault .undefined
                  | some _ =>
                    let outerTys := argTypes outerArgs
                    let outerVals := argValues outerArgs
                    if !refsValidInMemList mem1 outerTys outerVals ||
                        !spansPairwiseDisjoint
                          (refAccessSpansList outerTys outerVals) then
                      .fault (refsFaultV2 outerTys)
                    else
                      match derefSharedRefArgsV2 mem1 outerArgs with
                      | .error k => .fault k
                      | .ok typedArgs =>
                        enterCalleeV2 frame callers callerMem callee
                          calleeBody typedArgs locals1 mem1 dst target
            | .boxClone pointee =>
              if !MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
                  isUnsizedTy pointee || !isOwnedDataTyV2 pointee then
                .fault .unsupported
              else
                match layoutOfTyV2 pointee,
                    evalArgOperandsV2 body.locals frame.locals mem args with
                | none, _ => .fault .unsupported
                | _, .error k => .fault k
                | some lay, .ok (outerArgs, locals1, mem1) =>
                  match getElem? locals1 dst.localId with
                  | none => .fault .unsupported
                  | some .dead => .fault .undefined
                  | some _ =>
                    let outerTys := argTypes outerArgs
                    let outerVals := argValues outerArgs
                    if !refsValidInMemList mem1 outerTys outerVals ||
                        !spansPairwiseDisjoint
                          (refAccessSpansList outerTys outerVals) then
                      .fault (refsFaultV2 outerTys)
                    else
                      match outerArgs with
                      | [(.ref .shared (.box pt), .ptr selfPtr)] =>
                        if !MirTy.beq pt pointee then
                          .fault .unsupported
                        else
                          match readBoxFromRef mem1 false pointee selfPtr with
                          | .error k => .fault k
                          | .ok b =>
                            match b.len with
                            | some _ => .fault .unsupported
                            | none =>
                              let (mem2, newPtr) :=
                                if Nat.beq lay.size 0 then
                                  (mem1, danglingAligned lay.alignLog2)
                                else
                                  allocHeapBuffer mem1 lay.size lay.alignLog2
                              match writePlaceV2 body.locals locals1 mem2 dst
                                  (.box pointee) (.boxPtr newPtr none) with
                              | .error k => .fault k
                              | .ok (locals2, mem3) =>
                                enterCalleeV2 frame callers callerMem callee
                                  calleeBody
                                  [(.ref .shared pointee, .ptr b.ptr)]
                                  locals2 mem3 dst target
                      | _ => .fault .unsupported
            | .partialOrd _ _ =>
              if !isOptionOrderingTyV2 retTy || !MirTy.beq dstTy .bool ||
                  !Nat.beq args.length 2 then
                .fault .unsupported
              else
                match evalArgOperandsV2 body.locals frame.locals mem args with
                | .error k => .fault k
                | .ok (typedArgs, locals1, mem1) =>
                  match getElem? locals1 dst.localId with
                  | none => .fault .unsupported
                  | some .dead => .fault .undefined
                  | some _ =>
                    if tyListHasDynV2 (argTypes typedArgs) then .fault .unsupported else
                    match typedArgs with
                    | [(.ref .shared ty1, _), (.ref .shared ty2, _)] =>
                      if !MirTy.beq ty1 ty2 then
                        .fault .unsupported
                      else
                        enterCalleeV2 frame callers callerMem callee calleeBody
                          typedArgs locals1 mem1 dst target
                    | _ => .fault .unsupported
      | _, _ => .fault .unsupported

/-- Extract the caller call terminator's unwind action and any pending
`CallVia.boxClone` buffer to release on unwind. -/
noncomputable def callerUnwindInfoV2 (term : TerminatorKind) :
    Option (UnwindAction × Option (Place × MirTy)) :=
  match term with
  | .call _ _ _ _ uw | .callNe _ _ _ _ uw | .vtableCall _ _ _ _ _ uw
  | .callIndirect _ _ _ _ _ uw =>
    some (uw, none)
  | .callVia (.boxClone pt) _ _ dst _ uw =>
    some (uw, some (dst, pt))
  | .callVia _ _ _ _ _ uw =>
    some (uw, none)
  | _ => none

/-- Release the uninitialized `Box<pointee>` heap buffer allocated by
`evalCallViaV2 (.boxClone pointee)` when `T::clone` unwinds (matching
`Box<MaybeUninit<T>>`'s drop guard in `CopySpec::clone_one`), restoring `dst`
to uninitialized. -/
noncomputable def cleanupBoxCloneOnUnwindV2 (caller : FrameState)
    (mem : MemoryState) (dst : Place) (pointee : MirTy) :
    Except FaultKind (List LocalSlot × MemoryState) :=
  if !dst.projection.isEmpty then .error .unsupported
  else
    match layoutOfTyV2 pointee, getElem? caller.locals dst.localId with
    | some lay, some (.immediate (some (.boxPtr p none))) =>
      let memRes : Except FaultKind MemoryState :=
        if Nat.beq lay.size 0 then .ok mem
        else
          match p.allocId with
          | none => .error .undefined
          | some _ => retireHeapBuffer mem p
      match memRes, setElem? caller.locals dst.localId (liveUninitSlot (.box pointee)) with
      | .error k, _ => .error k
      | .ok _, none => .error .unsupported
      | .ok mem1, some locals1 => .ok (locals1, mem1)
    | _, _ => .error .unsupported

/-- Propagate an active stack unwind across caller frames `callers`, matching
`return_from_current_stack_frame(/* unwinding */ true)` and `unwind_to_block`
in `compiler/rustc_const_eval/src/interpret/{call,eval_context}.rs`:
- empty stack (`[]`): completes with `.done (.unwound _)` carrying post-mutation
  caller memory and live heap allocations;
- `.cleanup tgt`: transfers control in `caller` to cleanup block `tgt`
  (requiring `tgt` to be in bounds with `cleanup = true`);
- `.terminate`: aborts cleanly (`.done (.aborted _)`, unless
  `hasLocalPanicHandler = true`);
- `.unreachable`: faults `.undefined`;
- `.continue_`: deallocates `caller`'s stack locals and continues propagating
  up `rest`. -/
noncomputable def propagateUnwindV2 (p : Program) (mem : MemoryState)
    (callerMem : CallerMemory) :
    List FrameState → StepResult State TerminalOut
  | [] =>
    .done (.unwound (extractReturnMemoryV2 callerMem mem []))
  | caller :: rest =>
    match activeFrameBody p caller with
    | none => .fault .unsupported
    | some callerBody =>
      match getElem? callerBody.basicBlocks caller.blockIdx with
      | none => .fault .unsupported
      | some callerBb =>
        if !Nat.beq caller.stmtIdx callerBb.statements.length then
          .fault .unsupported
        else
          match callerUnwindInfoV2 callerBb.terminator with
          | none => .fault .unsupported
          | some (uw, boxCleanup?) =>
            let afterBox : Except FaultKind (FrameState × MemoryState) :=
              match boxCleanup? with
              | none => .ok (caller, mem)
              | some (dst, pt) =>
                match cleanupBoxCloneOnUnwindV2 caller mem dst pt with
                | .error k => .error k
                | .ok (locals1, mem1) =>
                  .ok ({ caller with locals := locals1 }, mem1)
            match afterBox with
            | .error k => .fault k
            | .ok (caller1, mem1) =>
              match uw with
              | .cleanup tgt =>
                match getElem? callerBody.basicBlocks tgt with
                | some tgtBb =>
                  if tgtBb.cleanup then
                    .step {
                      frames :=
                        { caller1 with blockIdx := tgt, stmtIdx := 0 } :: rest
                      callerMem
                      mem := mem1
                    }
                  else
                    .fault .unsupported
                | none => .fault .unsupported
              | .terminate =>
                if p.hasLocalPanicHandler then .fault .unsupported
                else .done (.aborted (extractCallerMemory callerMem mem1))
              | .unreachable => .fault .undefined
              | .continue_ =>
                match deallocateFrameLocalsV2 mem1 caller1.locals with
                | .error k => .fault k
                | .ok mem2 => propagateUnwindV2 p mem2 callerMem rest

/-- Multi-frame panic/unwind dispatch in Profile v2, agreeing with
`evalSingleFrameUnwindPanicV2` when `callers = []` and propagating `.continue_`
into `callers` when non-empty. -/
noncomputable def evalUnwindPanicV2 (p : Program) (body : Body)
    (frame : FrameState) (callers : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) (unwind : UnwindAction) :
    StepResult State TerminalOut :=
  if p.hasLocalPanicHandler then
    .fault .unsupported
  else
    match p.panicStrategy, unwind with
    | .abort, .continue_ | .abort, .unreachable | .abort, .terminate =>
      .done (.aborted (extractCallerMemory callerMem mem))
    | .abort, .cleanup _ => .fault .unsupported
    | .unwind, .cleanup tgt =>
      match getElem? body.basicBlocks tgt with
      | some tgtBb =>
        if tgtBb.cleanup then
          .step {
            frames := { frame with blockIdx := tgt, stmtIdx := 0 } :: callers
            callerMem
            mem
          }
        else
          .fault .unsupported
      | none => .fault .unsupported
    | .unwind, .terminate =>
      .done (.aborted (extractCallerMemory callerMem mem))
    | .unwind, .unreachable =>
      .fault .undefined
    | .unwind, .continue_ =>
      match deallocateFrameLocalsV2 mem frame.locals with
      | .error k => .fault k
      | .ok mem1 => propagateUnwindV2 p mem1 callerMem callers

/-- Execute `TerminatorKind.unwindResume` in Profile v2: requires `bb.cleanup`,
`p.panicStrategy = .unwind`, and `p.hasLocalPanicHandler = false`, deallocates
the active frame's stack locals, and propagates unwind into `callers`. -/
noncomputable def evalUnwindResumeV2 (p : Program) (bb : BasicBlock)
    (frame : FrameState) (callers : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) : StepResult State TerminalOut :=
  if !bb.cleanup || p.hasLocalPanicHandler then
    .fault .unsupported
  else
    match p.panicStrategy with
    | .abort => .fault .unsupported
    | .unwind =>
      match deallocateFrameLocalsV2 mem frame.locals with
      | .error k => .fault k
      | .ok mem1 => propagateUnwindV2 p mem1 callerMem callers

/-- Evaluate an `.assert` or `.coreCall` terminator in a non-root frame
(`callers ≠ []`) under `p.panicStrategy = .unwind`, routing panics through
`evalUnwindPanicV2` so `.continue_` unwinds into `callers`. -/
noncomputable def evalUnwindableTermWithCallersV2 (p : Program) (body : Body)
    (bb : BasicBlock) (frame : FrameState) (callers : List FrameState)
    (mem : MemoryState) (callerMem : CallerMemory) :
    StepResult State TerminalOut :=
  match p.panicStrategy with
  | .abort =>
    attachCallers callers
      (evalTerminatorV2 body bb frame mem callerMem p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks)
  | .unwind =>
    match bb.terminator with
    | .assert cond expected msg target unwind =>
      match evalPrimitiveOperandV2 body.locals frame.locals mem cond with
      | .error k => .fault k
      | .ok (condVal, locals1, mem1) =>
        match condVal with
        | .bool b =>
          if b == expected then
            attachCallers callers
              (jumpToBlock { frame with locals := locals1 } mem1 callerMem target)
          else if assertMsgMayPanicV2 msg p.overflowChecks then
            evalUnwindPanicV2 p body { frame with locals := locals1 } callers
              mem1 callerMem unwind
          else
            .fault .unsupported
        | _ => .fault .unsupported
    | .coreCall op args dst (some target) unwind =>
      if !dst.projection.isEmpty ||
          !coreCallOperandsAdmittedV2 frame.locals op args dst then
        .fault .unsupported
      else
        match getElem? body.locals dst.localId with
        | none => .fault .unsupported
        | some dstTy =>
          match evalArgOperandsV2 body.locals frame.locals mem args with
          | .error k => .fault k
          | .ok (typedArgs, locals1, mem1) =>
            match getElem? locals1 dst.localId with
            | none => .fault .unsupported
            | some .dead => .fault .undefined
            | some _ =>
              match (match op with
                | .memSizeOfVal _ | .memAlignOfVal _
                | .optionUnwrap _ | .tryBranchOption _ | .ptrReadUnaligned _ _
                | .neonLd1 _ =>
                  execCoreCallOpInBodyOutcome body mem1 op typedArgs dstTy
                | _ =>
                  execCoreCallOpWithMemOutcome mem1 op typedArgs dstTy) with
              | .fault k => .fault k
              | .panicked =>
                evalUnwindPanicV2 p body { frame with locals := locals1 } callers
                  mem1 callerMem unwind
              | .ok resVal mem2 =>
                match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
                | .error k => .fault k
                | .ok (locals2, mem3) =>
                  attachCallers callers
                    (jumpToBlock { frame with locals := locals2 } mem3 callerMem
                      target)
    | .coreCall .panicAbort args dst none unwind =>
      if !dst.projection.isEmpty then
        .fault .unsupported
      else
        match getElem? body.locals dst.localId,
            getElem? frame.locals dst.localId with
        | some .never, some (.immediate _)
        | some .never, some (.indirect _) =>
          match evalArgOperandsV2 body.locals frame.locals mem args with
          | .error k => .fault k
          | .ok (typedArgs, locals1, mem1) =>
            match validatePanicAbortArgs mem1 typedArgs with
            | .error k => .fault k
            | .ok () =>
              evalUnwindPanicV2 p body { frame with locals := locals1 } callers
                mem1 callerMem unwind
        | _, _ => .fault .unsupported
    | _ =>
      attachCallers callers
        (evalTerminatorV2 body bb frame mem callerMem p.panicStrategy
          p.hasLocalPanicHandler p.overflowChecks)

/-- Finish a `CallVia.boxClone pointee` call that the callee has returned
from with `retVal`: write `retVal` into the box that `evalCallViaV2` holds in
the caller's `dst` (`ptr::write(dst, src.clone())` in `CopySpec::clone_one`),
leaving `dst` unchanged, and continue the caller at `t`. `retVal` must be a
valid `pointee`, and nothing is written for a zero-sized `pointee`. -/
noncomputable def storeBoxCloneResultV2 (callerBb : BasicBlock)
    (caller : FrameState) (rest : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) (dst : Place) (t : BasicBlockId)
    (pointee : MirTy) (retVal : Val) : StepResult State TerminalOut :=
  if !Nat.beq caller.stmtIdx callerBb.statements.length ||
      !dst.projection.isEmpty || !checkValV2 retVal pointee then
    .fault .unsupported
  else
    let boxRes : Except FaultKind (Option Val) :=
      match getElem? caller.locals dst.localId with
      | some (.immediate v) => .ok v
      | some (.indirect mplace) => loadIndirectV2 mem (.box pointee) mplace
      | _ => .error .unsupported
    match boxRes, layoutOfTyV2 pointee with
    | .error k, _ => .fault k
    | .ok (some (.boxPtr p none)), some lay =>
      let memRes : Except FaultKind MemoryState :=
        if Nat.beq lay.size 0 then
          .ok mem
        else
          match p.allocId,
              encodeValV2 profileV2TargetEndian pointee retVal with
          | none, _ => .error .undefined
          | _, .error k => .error k
          | some aid, .ok bytes =>
            writeBytes mem ⟨aid, p.offsetBytes.toNat⟩ lay.alignLog2 bytes
      match memRes with
      | .error k => .fault k
      | .ok mem2 =>
        .step {
          frames := { caller with blockIdx := t, stmtIdx := 0 } :: rest
          callerMem
          mem := mem2
        }
    | .ok _, _ => .fault .unsupported

/-- Return from callee frame `frame` to `caller` in Profile v2, matching
`return_from_current_stack_frame` in
`compiler/rustc_const_eval/src/interpret/call.rs` and `cleanup_stack_frame`
in `compiler/rustc_const_eval/src/interpret/stack.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "// Remove the frame from the stack.
> let frame = self.pop_stack_frame_raw()?;
> // Copy the return value and remember the return continuation.
> if !unwinding {
>     self.copy_op_allow_transmute(&return_op, frame.return_place())?;"
> (`call.rs`)
>
> "// Cleanup: deallocate locals.
> ...
>     for local in &frame.locals {
>         self.deallocate_local(local.value)?;
>     }"
> (`stack.rs`)

The callee's `_0` must be initialized. The callee's stack allocations are
deallocated, after which every reference in the returned value must still be
valid with non-overlapping mutable references (so a reference into the
popped frame faults with `.undefined`). The value is written to the return
place `frame.retDst?` that `evalCallV2` recorded, and the caller continues at
`frame.retTarget?`. The caller frame is still at its call terminator, which
decides how the value is stored: a `.callNe` negates it, a
`.callVia (.refPartialEq negate)` negates it when `negate` is set, a
`.callVia (.partialOrd greater orEqual)` maps the `Option<Ordering>` to a
`bool` (`partialOrdResultV2`), and a `.callVia (.boxClone _)` writes it into
the heap buffer of the pending box held in the return place
(`storeBoxCloneResultV2`). -/
noncomputable def evalReturnToCallerV2 (p : Program) (body : Body)
    (bb : BasicBlock) (frame caller : FrameState) (rest : List FrameState)
    (mem : MemoryState) (callerMem : CallerMemory) :
    StepResult State TerminalOut :=
  if bb.cleanup then
    .fault .unsupported
  else
    match getElem? body.locals 0 with
    | none => .fault .unsupported
    | some retTy =>
      let retRes : Except FaultKind Val :=
        match getElem? frame.locals 0 with
        | some (.immediate (some v)) => .ok v
        | some (.immediate none) | some .dead | some (.partialTuple _)
        | some (.movedEnumDiscr _) =>
          .error .undefined
        | some (.indirect mplace) =>
          match loadIndirectV2 mem retTy mplace with
          | .ok (some v) => .ok v
          | .ok none => .error .undefined
          | .error k => .error k
        | none => .error .unsupported
      match retRes with
      | .error k => .fault k
      | .ok retVal =>
        match deallocateFrameLocalsV2 mem frame.locals with
        | .error k => .fault k
        | .ok mem1 =>
          if !(if !tyHasDynV2 retTy then
                refsValidInMem mem1 retTy retVal
               else
                refsValidInMemWithVTables body.vtables mem1 retTy retVal) ||
              !spansPairwiseDisjoint
                (if !tyHasDynV2 retTy then
                  valueAccessSpans mem1 retTy retVal
                 else
                  valueAccessSpansWithVTables body.vtables mem1 retTy retVal) then
            .fault .undefined
          else
            match frame.retDst?, frame.retTarget? with
            | some dst, some t =>
              match activeFrameBody p caller with
              | none => .fault .unsupported
              | some callerBody =>
                match getElem? callerBody.basicBlocks caller.blockIdx with
                | none => .fault .unsupported
                | some callerBb =>
                  match callerBb.terminator with
                  | .callVia (.boxClone pt) _ _ _ _ _ =>
                    storeBoxCloneResultV2 callerBb caller rest mem1 callerMem
                      dst t pt retVal
                  | _ =>
                  let resRes : Except FaultKind Val :=
                    match callerBb.terminator, retVal with
                    | .call _ _ _ _ _, _ | .callVia .optionMapOr _ _ _ _ _, _ => .ok retVal
                    | .vtableCall _ _ _ _ _ _, _ => .ok retVal
                    | .callIndirect _ _ _ _ _ _, _ => .ok retVal
                    | .callNe _ _ _ _ _, .bool b => .ok (.bool !b)
                    | .callVia (.refPartialEq negate) _ _ _ _ _, .bool b =>
                      .ok (.bool (if negate then !b else b))
                    | .callVia (.partialOrd greater orEqual) _ _ _ _ _, v =>
                      partialOrdResultV2 greater orEqual v
                    | _, _ => .error .unsupported
                  match resRes, getElem? callerBody.locals dst.localId with
                  | .error k, _ => .fault k
                  | .ok _, none => .fault .unsupported
                  | .ok resVal, some dstTy =>
                    if !Nat.beq caller.stmtIdx callerBb.statements.length ||
                        !dst.projection.isEmpty then
                      .fault .unsupported
                    else
                      match writePlaceV2 callerBody.locals caller.locals mem1
                          dst dstTy resVal with
                      | .error k => .fault k
                      | .ok (locals2, mem2) =>
                        .step {
                          frames := {
                            caller with
                            blockIdx := t
                            stmtIdx := 0
                            locals := locals2
                          } :: rest
                          callerMem
                          mem := mem2
                        }
            | _, _ => .fault .unsupported

/-- Single small-step transition in Profile v2.

The active frame is the head of `s.frames`, and its body is
`activeFrameBody` (Profile v2 never creates `sysrootOp?` frames). A `.call` or
`.callNe` terminator pushes a callee frame (`evalCallV2`), as does a
`.callVia` terminator (`evalCallViaV2`) or virtual dispatch
(`.vtableCall`, `evalVtableCallV2`). A `.return_`
terminator in the outermost frame finishes the execution (`evalTerminatorV2`),
while in a callee frame it pops the frame and resumes the caller
(`evalReturnToCallerV2`). Every other statement and terminator steps the
active frame alone, with the caller frames unchanged (`attachCallers`). -/
noncomputable def evalStepV2 (p : Program) (s : State) :
    StepResult State TerminalOut :=
  match s.frames with
  | frame :: callers =>
    match activeFrameBody p frame with
    | none => .fault .unsupported
    | some body =>
      match getElem? body.basicBlocks frame.blockIdx with
      | none => .fault .unsupported
      | some bb =>
        match getElem? bb.statements frame.stmtIdx with
        | some stmt =>
          attachCallers callers
            (evalStatementV2 body frame s.mem s.callerMem stmt)
        | none =>
          if Nat.beq frame.stmtIdx bb.statements.length then
            match bb.terminator with
            | .call callee args dst target unwind =>
              evalCallV2 p body frame callers s.mem s.callerMem callee args
                dst target unwind
            | .callNe eqCallee args dst target unwind =>
              evalCallV2 p body frame callers s.mem s.callerMem eqCallee args
                dst target unwind
            | .callVia via callee args dst target unwind =>
              evalCallViaV2 p body frame callers s.mem s.callerMem via callee
                args dst target unwind
            | .vtableCall traitId slotIdx args dst target unwind =>
              evalVtableCallV2 p body frame callers s.mem s.callerMem
                traitId slotIdx args dst target unwind
            | .callIndirect abi func args dst target unwind =>
              evalCallIndirectV2 p body frame callers s.mem s.callerMem
                abi func args dst target unwind
            | .return_ =>
              match callers with
              | [] =>
                evalTerminatorV2 body bb frame s.mem s.callerMem
                  p.panicStrategy p.hasLocalPanicHandler p.overflowChecks
              | caller :: rest =>
                evalReturnToCallerV2 p body bb frame caller rest s.mem
                  s.callerMem
            | .unwindResume =>
              match callers with
              | [] =>
                evalTerminatorV2 body bb frame s.mem s.callerMem
                  p.panicStrategy p.hasLocalPanicHandler p.overflowChecks
              | _ :: _ =>
                evalUnwindResumeV2 p bb frame callers s.mem s.callerMem
            | .assert _ _ _ _ _ | .coreCall _ _ _ _ _ =>
              match callers with
              | [] =>
                evalTerminatorV2 body bb frame s.mem s.callerMem
                  p.panicStrategy p.hasLocalPanicHandler p.overflowChecks
              | _ :: _ =>
                match bb.terminator, p.panicStrategy with
                | .assert _ _ _ _ .continue_, .unwind
                | .coreCall _ _ _ _ .continue_, .unwind =>
                  evalUnwindableTermWithCallersV2 p body bb frame callers s.mem
                    s.callerMem
                | _, _ =>
                  attachCallers callers
                    (evalTerminatorV2 body bb frame s.mem s.callerMem
                      p.panicStrategy p.hasLocalPanicHandler p.overflowChecks)
            | _ =>
              attachCallers callers
                (evalTerminatorV2 body bb frame s.mem s.callerMem
                  p.panicStrategy p.hasLocalPanicHandler p.overflowChecks)
          else
            .fault .unsupported
  | [] => .fault .unsupported

/-- Extract the payload of a returning `CoreCallOp.fmtWriteStr` terminator. -/
noncomputable def fmtWriteStrTerm? :
    TerminatorKind → Option (List Operand × Place × BasicBlockId × UnwindAction)
  | .coreCall .fmtWriteStr args dst (some target) unwind =>
    some (args, dst, target, unwind)
  | _ => none

/-- Whether state `s` is positioned at a returning `CoreCallOp.fmtWriteStr`
terminator, where Profile v2 branches demonically across `c ∈ {0, 1, 2}`
(`ValidChoiceV2`). -/
noncomputable def isFmtWriteStrStepV2 (p : Program) (s : State) : Bool :=
  match s.frames with
  | frame :: _ =>
    match activeFrameBody p frame with
    | none => false
    | some body =>
      match getElem? body.basicBlocks frame.blockIdx with
      | none => false
      | some bb =>
        if Nat.beq frame.stmtIdx bb.statements.length then
          (fmtWriteStrTerm? bb.terminator).isSome
        else
          false
  | [] => false

/-- Admissible demonic choice predicate for Profile v2 small-step transitions
(`StepV2` / `WellFormedV2`): deterministic (`c = 0`) at every state except a
returning `CoreCallOp.fmtWriteStr` terminator, where `c ∈ {0, 1, 2}` models
`Ok(())`, `Err(core::fmt::Error)`, and an underlying `<dyn fmt::Write>` panic
respectively. Always inhabited by `c = 0`. -/
noncomputable def ValidChoiceV2 (p : Program) (s : State) (c : Choice) : Prop :=
  if isFmtWriteStrStepV2 p s = true then
    c = 0 ∨ c = 1 ∨ c = 2
  else
    c = 0

/-- Execute a returning `CoreCallOp.fmtWriteStr` terminator at demonic choice
`c : Choice`, validating `&mut Formatter`, `&str` (including UTF-8), and the
`Result<(), core::fmt::Error>` destination before branching on `c`. -/
noncomputable def evalFmtWriteStrStepV2 (p : Program) (body : Body)
    (frame : FrameState) (callers : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) (args : List Operand) (dst : Place)
    (target : BasicBlockId) (unwind : UnwindAction) (c : Choice) :
    StepResult State TerminalOut :=
  if !dst.projection.isEmpty ||
      !coreCallOperandsAdmittedV2 frame.locals .fmtWriteStr args dst then
    .fault .unsupported
  else
    match getElem? body.locals dst.localId with
    | none => .fault .unsupported
    | some dstTy =>
      match evalArgOperandsV2 body.locals frame.locals mem args with
      | .error k => .fault k
      | .ok (typedArgs, locals1, mem1) =>
        match getElem? locals1 dst.localId with
        | none => .fault .unsupported
        | some .dead => .fault .undefined
        | some _ =>
          match execFmtWriteStrOutcome mem1 typedArgs dstTy c with
          | .fault k => .fault k
          | .panicked =>
            evalUnwindPanicV2 p body { frame with locals := locals1 } callers
              mem1 callerMem unwind
          | .ok resVal mem2 =>
            match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
            | .error k => .fault k
            | .ok (locals2, mem3) =>
              attachCallers callers
                (jumpToBlock { frame with locals := locals2 } mem3 callerMem target)

/-- Choice-indexed Profile v2 small-step evaluator: dispatches returning
`CoreCallOp.fmtWriteStr` terminators through `evalFmtWriteStrStepV2` at choice
`c` (when deterministic `evalStepV2` fails closed with `.fault .unsupported`)
and agrees with deterministic `evalStepV2` on every other state. -/
noncomputable def evalStepV2Choice (p : Program) (c : Choice) (s : State) :
    StepResult State TerminalOut :=
  match evalStepV2 p s with
  | .fault .unsupported =>
    match s.frames with
    | frame :: callers =>
      match activeFrameBody p frame with
      | some body =>
        match getElem? body.basicBlocks frame.blockIdx with
        | some bb =>
          if Nat.beq frame.stmtIdx bb.statements.length then
            match fmtWriteStrTerm? bb.terminator with
            | some (args, dst, target, unwind) =>
              evalFmtWriteStrStepV2 p body frame callers s.mem s.callerMem
                args dst target unwind c
            | none => .fault .unsupported
          else
            .fault .unsupported
        | none => .fault .unsupported
      | none => .fault .unsupported
    | [] => .fault .unsupported
  | other => other


/-! ### Cluster: CallsTermV2 — Tree Borrows Call & Terminator Hooks -/

/-- Statements, direct calls and block transfers cannot terminate an
activation. Keep that restriction explicit when lifting to the step
type that also retains the state at thread exit. -/
noncomputable def tbContinueStep (r : StepResult StateTb TerminalOut) :
    StepResult StateTb (TerminalOut × StateTb) :=
  match r with
  | .fault k => .fault k
  | .step st => .step st
  | .done _ => .fault .unsupported

/-- Retire each stack slot exactly as at `StorageDead`. A slot can have
a protector in a different frame even after this frame exits. The
deallocation write, check for remaining protectors and removal of stored
tags are all required. See `deallocateLocalTb` and `tbDeallocationAccess`
for the pinned Tree Borrows deallocation rule. -/
noncomputable def tbRetireSlots (st : StateTb) :
    List LocalSlot → Except FaultKind StateTb
  | [] => .ok st
  | slot :: rest =>
    match deallocateLocalTb st slot with
    | .error k => .error k
    | .ok st1 => tbRetireSlots st1 rest

/-- Release protector frame `frameId`, deallocate callee stack locals, and
purge freed stack allocations from `memTags`. -/
noncomputable def tbExitFrameAndClean (st : StateTb) (frameId : Nat)
    (slots : List LocalSlot) : Except FaultKind StateTb :=
  match miriExitCallFrame st.mem st.tbState frameId with
  | .err _ _ => .error .undefined
  | .ok tb' => tbRetireSlots { st with tbState := tb' } slots

/-- Static admission of a non-external callee for Tree Borrows calls
(lifts `!bodyMixesRefsAndRawPtrsV2` while enforcing
`!bodyMixesHeapHandleAndRawPtrTb`). Both safe and `unsafe` intra-crate callees
are admitted: `evalCallTb` enforces Tree Borrows retagging and protectors
across the call, and `Trusted.Framework.MirProfileV3Tb` enforces
`Trusted.MirSemantics.CallSiteSafetyTbWith` to discharge the callee's safety
precondition at every reachable call site. Unlike `bodyCallAdmittedV2`,
callees may take or return references behind references (`&mut &mut T`,
`&mut StructWithRef`); their arguments get a shallow `FnEntry` retag of the
outer reference, as in Miri. -/
noncomputable def bodyCallAdmittedTb (callee : Body) : Bool :=
  !callee.isExternal && abiAdmittedV2 callee.abi && !callee.basicBlocks.isEmpty &&
    Nat.blt callee.argumentCount callee.locals.length &&
    storageAnnotationsInBounds callee && discriminantTypesValidV2 callee &&
    castTypesValid callee && assertConditionTypesValid callee &&
    callee.locals.all isSupportedTbLocalTy &&
    !bodyMixesHeapHandleAndRawPtrTb callee &&
    bodyFakeAddressOfValidV2 callee &&
    callee.locals.all (recTyWfV2 Option.none)

/-- Enter a checked direct callee or callback. The calling frame already
reflects evaluation of all call operands. Both paths use the same argument
validation, FnEntry reborrows and protector lifetime. -/
noncomputable def enterCalleeTb (progMeta : TbProgramMeta) (p : Program)
    (f : FrameTb) (rest : List FrameTb) (st1 : StateTb)
    (callee : DefId) (calleeBody : Body) (typedArgs : List (MirTy × Val))
    (argTags : List TbTagVal) (dst : Place) (target : Option BasicBlockId) :
    StepResult StateTb TerminalOut :=
  let paramTys := (calleeBody.locals.drop 1).take calleeBody.argumentCount
  let argVals := argValues typedArgs
  let calleeMeta := lookupBodyTbMeta callee calleeBody.tbMeta progMeta.bodyMeta
  if !typedArgsMatchV2 typedArgs paramTys ||
      !checkArgsMatchV2 argVals paramTys then .fault .unsupported
  else if !entryRefsValidTb calleeMeta st1.mem 1 paramTys argVals p.vtables ||
      !ownedTreeOkWithVTablesV2 p.vtables st1.mem paramTys argVals ||
      ((calleeMeta.implicitWrites ||
          paramTys.any tyReachesHeapTb ||
          (tyListHasDynV2 paramTys && vtablesHaveHeapHandleTb p.vtables)) &&
        !spansPairwiseDisjoint
          (tbEntryValueSpans calleeMeta st1.mem 1 paramTys argVals p.vtables)) then
    .fault .undefined
  else
    let calleeFid := st1.nextFrameId
    match miriBeginFrame st1.tbState calleeFid with
    | .err _ _ => .fault .undefined
    | .ok tbBegin =>
      let st2 := { st1 with nextFrameId := calleeFid + 1, tbState := tbBegin }
      match tbRetagParamsLoop calleeMeta st2 (Option.some calleeFid)
          1 paramTys argVals argTags p.vtables with
      | .error k => .fault k
      | .ok (st3, retaggedArgTags) =>
        let calleeTb : FrameTb := {
          frameId := calleeFid
          frame := {
            defId := callee, blockIdx := 0, stmtIdx := 0
            locals := initLocalsLoop calleeBody argVals 0 calleeBody.locals
            retDst? := Option.some dst, retTarget? := target
          }
          localTags := tbInitCallLocalTags calleeBody.argumentCount
            retaggedArgTags 0 calleeBody.locals
        }
        .step { st3 with frames := calleeTb :: f :: rest }

/-- Both Option encodings must belong to one mapper family. In
particular, the struct case validates the two enum layouts independently.
A mapped field need not have its enclosing struct's size or tag offset. -/
noncomputable def optionMapStructTb (ty : MirTy) : Option MirTy :=
  match ty with
  | .adtEnum _ [.struct_ _ [], .struct_ _ [inner]] =>
    match inner with
    | .struct_ _ _ =>
      if tbOptionData inner && tbOptionMatches inner ty then Option.some inner else Option.none
    | _ => Option.none
  | _ => Option.none

noncomputable def optionMapTypesTb (ty dstTy : MirTy) : Option (MirTy × MirTy) :=
  match indexOptionInner ty, indexOptionInner dstTy with
  | Option.some src, Option.some dst => Option.some (src, dst)
  | _, _ =>
    match optionMapStructTb ty, optionMapStructTb dstTy with
    | Option.some src, Option.some dst => Option.some (src, dst)
    | _, _ => Option.none

/-- Reconstruct the declared Option encoding for both arms of map. -/
noncomputable def wrapMapOptionTb (dstTy : MirTy) (result : Option Val) :
    Except FaultKind Val :=
  let output :=
    match indexOptionInner dstTy with
    | Option.none => optionMapStructTb dstTy
    | Option.some t => Option.some t
  match output with
  | Option.none => .error .unsupported
  | Option.some inner =>
    match dstTy, result with
    | .option _, v => .ok (.optionVal v)
    | .adtEnum _ _, Option.none => .ok (.adtVal 0 (.tuple []))
    | .adtEnum _ _, Option.some x =>
      if checkValV2 x inner then .ok (.adtVal 1 (.tuple [x])) else .error .undefined
    | _, _ => .error .unsupported

/-- Write a contract result when no callback needs to run. -/
noncomputable def finishCallbackTb (body : Body) (f : FrameTb)
    (rest : List FrameTb) (st : StateTb) (dst : Place) (dstTy : MirTy)
    (target : BasicBlockId) (result : Val) : StepResult StateTb TerminalOut :=
  match writePlaceTb body.locals f.frame.locals f.localTags st dst dstTy result .none with
  | .error k => .fault k
  | .ok (locals, tags, st1) =>
    jumpToBlockTb { f with frame := { f.frame with locals := locals }
                           localTags := tags } rest st1 target

/-- The None branch does not enter a callback frame. The Some branch
passes exactly the payload. evalReturnToCallerTb wraps the callback's
result at the original call site. See `CallVia.optionMap`. -/
noncomputable def evalOptionMapTb (progMeta : TbProgramMeta) (p : Program)
    (body : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (callee : DefId) (cb : Body) (args : List (MirTy × Val))
    (dst : Place) (dstTy : MirTy) (target : BasicBlockId) :
    StepResult StateTb TerminalOut :=
  match args, cb.locals with
  | [(ty, opt), (envTy, .tuple [])], ret :: param :: input :: _ =>
    match optionMapTypesTb ty dstTy, emptyCallbackReceiverTb envTy param with
    | Option.some (src, dstInner), Option.some receiver =>
      if !Nat.beq cb.argumentCount 2 || !MirTy.beq input src || !MirTy.beq ret dstInner then
        .fault .unsupported
      else if !checkValV2 opt ty || !checkValV2 (.tuple []) envTy then .fault .undefined
      else
        match tbOptionPayload ty opt with
        | .error k => .fault k
        | .ok Option.none =>
          match wrapMapOptionTb dstTy Option.none with
          | .error k => .fault k
          | .ok v => finishCallbackTb body f rest st dst dstTy target v
        | .ok (Option.some x) =>
          enterCalleeTb progMeta p f rest st callee cb
            [(param, receiver), (input, x)] [.none, .none] dst (Option.some target)
    | _, _ => .fault .unsupported
  | _, _ => .fault .unsupported

/-- Resolve receiver `MiriTypeFacts` for a `CoreCallOp` (failing closed when a
reference receiver is projected and `tmeta.localFacts` is non-empty). -/
noncomputable def tbCoreRecvFacts (tmeta : TbTypeMeta) (args : List Operand)
    (typedArgs : List (MirTy × Val)) : Except FaultKind MiriTypeFacts :=
  match args with
  | .copy ⟨lid, []⟩ :: _ | .move ⟨lid, []⟩ :: _ => .ok (lookupLocalFacts lid tmeta.localFacts)
  | _ =>
    match typedArgs with
    | (.ref _ _, _) :: _ =>
      if tmeta.localFacts.isEmpty then .ok { isFreeze := true } else .error .unsupported
    | _ => .ok { isFreeze := true }

/-- The fold owns the Windows loan or the mapper environment. Release it
on completion and on propagation out of a callback. -/
noncomputable def releaseFoldTb (st : StateTb) (pending : Option IteratorFoldTb) :
    Except FaultKind StateTb :=
  match pending with
  | Option.none | Option.some (.mapped _ _ _ _ _) => .ok st
  | Option.some (.borrowedMap _ _ _ slot _ _) =>
    deallocateLocalTb st (.indirect slot)
  | Option.some (.zipPrefix _ _ _ _ mp) => deallocateLocalTb st (.indirect mp)
  | Option.some (.windows fid _ _ _ _) =>
    match miriExitCallFrame st.mem st.tbState fid with
    | .err _ _ => .error .undefined
    | .ok tbEnd => .ok { st with tbState := tbEnd }

/-- Run up to the next predicate call, preserving the cursor loan across
all callbacks. A false result ends the fold before calling next again.
The original arguments were consumed exactly once by `evalCallTb`.
See `CallVia.windowsAll` for the pinned loop and short circuit. -/
noncomputable def advanceWindowsTb (progMeta : TbProgramMeta) (p : Program)
    (body : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (callee : DefId) (cb : Body) (dst : Place) (dstTy : MirTy)
    (target : BasicBlockId) (pending : IteratorFoldTb) (keepGoing : Bool) :
    StepResult StateTb TerminalOut :=
  let finish (s : StateTb) (b : Bool) :=
    match releaseFoldTb s (Option.some pending) with
    | .error k => StepResult.fault k
    | .ok s1 =>
      finishCallbackTb body { f with pending := Option.none } rest s1
        dst dstTy target (.bool b)
  match pending, cb.locals with
  | .windows _ ty cursor tag envTy, .bool :: param :: input :: _ =>
    if !Nat.beq cb.argumentCount 2 || !MirTy.beq dstTy .bool ||
        !MirTy.beq input (.ref .shared (.slice (.int .isize false))) then
      .fault .unsupported
    else
      match sharedCursorBytesTb ty, param, emptyCallbackReceiverTb envTy param with
      | Option.some (24, 16), .ref _ _, Option.some receiver =>
        if !keepGoing then finish st false
        else
          let callerMeta := lookupBodyTbMeta f.frame.defId body.tbMeta progMeta.bodyMeta
          match tbBeginTransientSliceCall callerMeta { isFreeze := true } st
              (.ref .mut ty) (.ptr cursor) tag p.vtables with
          | .error k => .fault k
          | .ok (fid, st1, selfTag) =>
            match tbEndTransientSliceCall fid (tbNextSharedCursor st1 ty cursor selfTag) with
            | (.fault k, _, _) => .fault k
            | (.ok (.optionVal Option.none) _, _, st2) => finish st2 true
            | (.ok (.optionVal (Option.some x)) _, itemTag, st2) =>
              enterCalleeTb progMeta p { f with pending := Option.some pending }
                rest st2 callee cb [(param, receiver), (input, x)]
                [.none, itemTag] dst (Option.some target)
            | _ => .fault .unsupported
      | _, _, _ => .fault .unsupported
  | _, _ => .fault .unsupported

/-- Start the default Iterator::all on a private Windows cursor. -/
noncomputable def evalWindowsAllTb (progMeta : TbProgramMeta) (p : Program)
    (body : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (callee : DefId) (cb : Body) (args : List Operand)
    (typedArgs : List (MirTy × Val)) (tags : List TbTagVal)
    (dst : Place) (dstTy : MirTy) (target : BasicBlockId) :
    StepResult StateTb TerminalOut :=
  let callerMeta := lookupBodyTbMeta f.frame.defId body.tbMeta progMeta.bodyMeta
  match typedArgs, tags, tbCoreRecvFacts callerMeta args typedArgs with
  | [(.ref .mut ty, .ptr cursor), (envTy, .tuple [])], [tag, _], .ok facts =>
    match tbBeginTransientSliceCall callerMeta facts st (.ref .mut ty)
        (.ptr cursor) tag p.vtables with
    | .error k => .fault k
    | .ok (fid, st1, selfTag) =>
      advanceWindowsTb progMeta p body f rest st1 callee cb dst dstTy target
        (.windows fid ty cursor selfTag envTy) true
  | _, _, _ => .fault .unsupported

/-- Execute the bounded default sum until it finishes or calls the
mapper once. The cursor is already moved. Keep it in the suspended
frame, together with the current index and accumulated usize. -/
noncomputable def advanceMappedSumTb (progMeta : TbProgramMeta) (p : Program)
    (body : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (callee : DefId) (cb : Body) (dst : Place) (dstTy : MirTy)
    (target : BasicBlockId) (ty : MirTy) (v : Val) (tags : TbTagVal)
    (index total : Nat) : StepResult StateTb TerminalOut :=
  let word := MirTy.int .isize false
  match ty, cb.locals with
  | .struct_ _ [.ref .shared (.slice elem), _, envTy], ret :: param :: input :: _ =>
    if !Nat.beq cb.argumentCount 2 || !MirTy.beq ret word || !MirTy.beq dstTy word ||
        !MirTy.beq input (.ref .shared elem) then .fault .unsupported
    else
      match param, emptyCallbackReceiverTb envTy param with
      | .ref _ _, Option.some receiver =>
        match tbCowMapInput st.mem ty v tags index with
        | .error k => .fault k
        | .ok Option.none =>
          finishCallbackTb body { f with pending := Option.none } rest st dst
            dstTy target (usizeScalarVal total)
        | .ok (Option.some (item, parent)) =>
          match tbReborrowVal st Option.none .default_ false input item parent
              { isFreeze := true } Option.none p.vtables with
          | .error k => .fault k
          | .ok (st1, itemTag) =>
            let pending := IteratorFoldTb.mapped ty v tags index total
            enterCalleeTb progMeta p { f with pending := Option.some pending }
              rest st1 callee cb [(param, receiver), (input, item)]
              [.none, itemTag] dst (Option.some target)
      | _, _ => .fault .unsupported
  | _, _ => .fault .unsupported

/-- The direct slice fold uses every element, in order. The caller owns
one stable, stack-backed FnMut environment across all callbacks. Reborrow
it as mutable on every iteration for the concrete FnMut body. The callback
frame protects both arguments, and a failed load in the callback remains a
failure of that body.

rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/slice/iter/macros.rs:259-288
> acc = f(acc, unsafe { & $( $mut_ )? *self.ptr.add(i).as_ptr() });
> i = unsafe { i.unchecked_add(1) };
> if i == len {
>     break;
> }
library/core/src/iter/adapters/map.rs:84-89,124-129
> mut f: impl FnMut(T) -> B,
> move |acc, elt| g(acc, f(elt))
> self.iter.fold(init, map_fold(self.f, g))

Capture checks FnMut resolution in `closures::resolve_adapter`. -/
noncomputable def advanceBorrowedMapTb (progMeta : TbProgramMeta) (p : Program)
    (body : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (callee : DefId) (cb : Body) (dst : Place) (dstTy : MirTy)
    (target : BasicBlockId) (ty : MirTy) (v : Val) (tags : TbTagVal)
    (slot : MemPlace) (index total : Nat) : StepResult StateTb TerminalOut :=
  let word := MirTy.int .isize false
  let pending := IteratorFoldTb.borrowedMap ty v tags slot index total
  match ty, v, tags, cb.locals, layoutOfTyV2 word with
  | .struct_ _ [_, envTy], .tuple [.slicePtr q len, _], .seq [parent, _],
      ret :: param :: input :: _, Option.some lay =>
    if !isIndexMapTb ty || !Nat.beq cb.argumentCount 2 || !MirTy.beq ret word ||
        !MirTy.beq dstTy word || !MirTy.beq param (.ref .mut envTy) ||
        !MirTy.beq input (.ref .shared word) || !Nat.beq slot.offset 0 then
      .fault .unsupported
    else if Nat.beq index len.toNat then
      match releaseFoldTb st (Option.some pending) with
      | .error k => .fault k
      | .ok s =>
        finishCallbackTb body { f with pending := Option.none } rest s dst
          dstTy target (usizeScalarVal total)
    else if !Nat.blt index len.toNat then .fault .unsupported
    else
      match ptrAdvanceElem st.mem lay.size q index with
      | .error k => .fault k
      | .ok ptr =>
        let item := Val.ptr ptr
        let env := Val.ptr ⟨Option.some slot.allocId, 0, .isize⟩
        let root := tbStampValFromRoots st.allocRootTags env
        match tbReborrowVal st Option.none .default_ false input item parent
            { isFreeze := true } Option.none p.vtables with
        | .error k => .fault k
        | .ok (s, itemTag) =>
          match tbReborrowVal s Option.none .default_ false param env root
              { isFreeze := true } Option.none p.vtables with
          | .error k => .fault k
          | .ok (s1, envTag) =>
            enterCalleeTb progMeta p { f with pending := Option.some pending }
              rest s1 callee cb [(param, env), (input, item)]
              [envTag, itemTag] dst (Option.some target)
  | _, _, _, _, _ => .fault .unsupported

/-- Move the borrowed mapper into one private slot. The ordinary
`promoteLocalToMemoryTb` copies its field tag together with its bytes.
See `advanceBorrowedMapTb` for the pinned use of the same mapper. -/
noncomputable def startMappedSumTb (progMeta : TbProgramMeta) (p : Program)
    (body : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (callee : DefId) (cb : Body) (dst : Place) (dstTy : MirTy)
    (target : BasicBlockId) (ty : MirTy) (v : Val) (tags : TbTagVal) :
    StepResult StateTb TerminalOut :=
  if isIndexMapTb ty then
    match ty, v, tags with
    | .struct_ _ [_, envTy], .tuple [_, env], .seq [_, envTag] =>
      match promoteLocalToMemoryTb [envTy] [.immediate (Option.some env)] [envTag] st 0 with
      | .error k => .fault k
      | .ok (_, slot, _, _, s) =>
        advanceBorrowedMapTb progMeta p body f rest s callee cb dst dstTy
          target ty v tags slot 0 0
    | _, _, _ => .fault .unsupported
  else advanceMappedSumTb progMeta p body f rest st callee cb dst dstTy target ty v tags 0 0


/-- Slice Iter implements the trusted random access used by Zip.
The successful branch forms a fresh shared reference at this index
with its parent slice's provenance.
"self.a.__iterator_get_unchecked(i)" and
"self.b.__iterator_get_unchecked(i)" in
library/core/src/iter/adapters/zip.rs:297-315, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. -/
noncomputable def prefixItemTb (st : StateTb) (p : PtrVal)
    (parent : TbTagVal) (i : Nat) : Except FaultKind (StateTb × Val × TbTagVal) :=
  match ptrAdvanceElem st.mem 1 p i with
  | .error k => .error k
  | .ok q =>
    match tbReborrowVal st Option.none .default_ false
        (.ref .shared (.int .i8 false)) (.ptr q) parent { isFreeze := true } Option.none with
    | .error k => .error k
    | .ok (st1, t) => .ok (st1, .ptr q, t)

/-- Create the local pair in the body of TakeWhile's fold and borrow it
as in "if p(&x)". Its two pointer tags are written to the actual tuple
field offsets. A normal return or an unwind must retire this stack slot
after the predicate's own protector has gone away. -/
noncomputable def prefixPairTb (st : StateTb) (pair : MirTy)
    (left right : PtrVal) (lt rt : TbTagVal) (i : Nat) :
    Except FaultKind (StateTb × Val × TbTagVal × MemPlace) :=
  match pair with
  | .struct_ l [.ref .shared (.int .i8 false), .ref .shared (.int .i8 false)] =>
    if !Nat.ble l.id 4294967295 || !Nat.beq l.size 16 || !Nat.beq l.alignLog2 3 ||
        !(l.fieldOffsets == [0, 8] || l.fieldOffsets == [8, 0]) then .error .unsupported
    else
      match prefixItemTb st left lt i with
      | .error k => .error k
      | .ok (st1, a, atag) =>
        match prefixItemTb st1 right rt i with
        | .error k => .error k
        | .ok (st2, b, btag) =>
          let slot := LocalSlot.immediate (Option.some (.tuple [a, b]))
          match evalRefRvalueTb { localFacts := [] } 0 [pair] [slot] [.seq [atag, btag]] st2
              (.ref .shared pair) .shared ⟨0, []⟩ with
          | .error k => .error k
          | .ok (arg, tag, [.indirect mp], _, st3) => .ok (st3, arg, tag, mp)
          | .ok _ => .error .unsupported
  | _ => .error .unsupported

/-- Run the captured predicate on one pair. The current index is
also the count of successful invocations. It never exceeds the shorter
slice length, so neither the addition nor the final conversion can
overflow. Never borrow the next element on a false result. -/
noncomputable def advancePrefixCountTb (progMeta : TbProgramMeta) (p : Program)
    (body : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (callee : DefId) (cb : Body) (dst : Place) (dstTy : MirTy)
    (target : BasicBlockId) (ty : MirTy) (cursor : Val) (tag : TbTagVal)
    (i : Nat) (keepGoing : Bool) : StepResult StateTb TerminalOut :=
  match ty, cursor, tag, cb.locals with
  | .struct_ _ [_, _, env], .tuple [.slicePtr a n, .slicePtr b m, .tuple []],
      .seq [lt, rt, _], .bool :: param :: (.ref .shared pair) :: _ =>
    if !isPrefixCursorTb ty || !Nat.beq cb.argumentCount 2 ||
        !MirTy.beq dstTy (.int .isize false) then .fault .unsupported
    else
      let bound := Nat.min n.toNat m.toNat
      match param, emptyCallbackReceiverTb env param with
      | .ref _ _, Option.some receiver =>
        if !Nat.ble i bound then .fault .unsupported
        else if !keepGoing || Nat.beq i bound then
          finishCallbackTb body { f with pending := Option.none } rest st dst dstTy
            target (usizeScalarVal i)
        else match prefixPairTb st pair a b lt rt i with
          | .error k => .fault k
          | .ok (st1, arg, argTag, slot) =>
            let pending := IteratorFoldTb.zipPrefix ty cursor tag i slot
            enterCalleeTb progMeta p { f with pending := Option.some pending }
              rest st1 callee cb [(param, receiver), (.ref .shared pair, arg)]
              [.none, argTag] dst (Option.some target)
      | _, _ => .fault .unsupported
  | _, _, _, _ => .fault .unsupported

/-- Immutable Arc-backed page and entry accessors. The only
raw pointer is the encapsulated Arc slot. All inputs and outputs
are shared borrows. A call can only extract a byte view or borrow
a subrange. Check each nested call against every active frame. -/
noncomputable def tbArcViewLocals : List MirTy → Bool
  | [bytes, .ref .shared (.struct_ l (arc :: fields)), result, .ref .shared slot] =>
    let view := MirTy.ref .shared (.slice (.int .i8 false))
    MirTy.beq bytes view && MirTy.beq result view &&
      isByteArcTb arc && MirTy.beq slot arc && tbOptionFields fields &&
      (layoutOfTyV2 (.struct_ l (arc :: fields))).isSome
  | [bytes, .ref .shared (.struct_ _ (page :: parts)), a, b, c, d, .ref .shared receiver,
      .range (.int .isize false), .ref .shared (.range (.int .isize false))] =>
    let view := MirTy.ref .shared (.slice (.int .i8 false))
    [bytes,a,b,c,d].all (fun t => MirTy.beq t view) &&
      MirTy.beq receiver page && (tbByteArcRecordOffset page).isSome &&
      parts.all (fun t => match t with
        | .unit | .range (.int .isize false) => true
        | _ => false)
  | _ => false

noncomputable def tbArcViewCallee (callee : Body) : Bool :=
  Nat.beq callee.argumentCount 1 && !callee.isUnsafe && !callee.isExternal &&
    callee.vtables.isEmpty && tbArcViewLocals callee.locals &&
    callee.basicBlocks.all (fun bb =>
      !bb.cleanup &&
      bb.statements.all (fun s => match s with
        | .storageLive _ | .storageDead _ => true
        | .assign ⟨_, []⟩ (.ref .shared ⟨_, [.deref]⟩)
        | .assign ⟨_, []⟩ (.ref .shared ⟨_, [.deref, .field _ _]⟩) => true
        | _ => false) &&
      match bb.terminator with
      | .return_ => true
      | .call _ [.move ⟨6, []⟩] ⟨5, []⟩ (.some _) .unreachable
      | .coreCall .arcAsBytes [.move ⟨3, []⟩] ⟨2, []⟩ (.some _) .unreachable
      | .coreCall .rangeClone [.move ⟨8, []⟩] ⟨7, []⟩ (.some _) .unreachable
      | .coreCall (.sliceIndexRange .shared (.int .i8 false))
          [.move ⟨4, []⟩, .move ⟨7, []⟩] ⟨3, []⟩ (.some _) .unreachable => true
      | _ => false)

/-- No raw/heap combination across direct calls except a protected
page view inside a checked read-only entry. Capture also rejects
writable peers in its transitive call graph. Indirect and vtable
calls retain their original exclusion. -/
noncomputable def tbArcViewConflict (parent callee : Body) (direct : Bool) : Bool :=
  parent.locals.any tyHasHeapHandleTb &&
    !(direct && (tbBoundQuery parent || tbArcCopyResult parent) && tbArcViewCallee callee)

/-- Call setup is shared with direct signature-only calls. Their
admission test differs but they must check the same arguments, moves,
transient frame, stack restrictions and Tree Borrows protectors. -/
noncomputable def evalCallWithTb (admitted : Body → Bool)
    (progMeta : TbProgramMeta) (p : Program)
    (callerBody : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (callee : DefId) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction)
    (via : Option CallVia := Option.none) :
    StepResult StateTb TerminalOut :=
  match target with
  | Option.none => .fault .unsupported
  | Option.some exit =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !dst.projection.isEmpty || !moveDefinitelyDisjoint args dst ||
        callInPlaceArgsV2 f.frame.locals args ||
        localIsIndirectV2 f.frame.locals dst.localId then .fault .unsupported
    else
      match getElem? callerBody.locals dst.localId, getElem? p.bodies callee with
      | Option.some dstTy, Option.some calleeBody =>
        if !admitted calleeBody ||
            (bodyHasRawPtrLocalTb calleeBody &&
              (f :: rest).any (fun fr =>
                match getElem? p.bodies fr.frame.defId with
                | Option.some b => tbArcViewConflict b calleeBody via.isNone
                | Option.none => true)) then
          .fault .unsupported
        else if !((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
              vtableDescListBeq calleeBody.vtables p.vtables) ||
            (bodyHasRawPtrLocalTb calleeBody && vtablesHaveHeapHandleTb p.vtables) ||
            (calleeBody.locals.any tyHasHeapHandleTb &&
              (f :: rest).any (fun fr =>
                match getElem? p.bodies fr.frame.defId with
                | Option.some b => bodyHasRawPtrLocalTb b
                | Option.none => true)) then
          .fault .unsupported
        else
          match getElem? calleeBody.locals 0 with
          | Option.none => .fault .unsupported
          | Option.some retTy =>
            if via.isNone && !MirTy.beq retTy dstTy then .fault .unsupported
            else
              match evalArgOperandsTb callerBody.locals f.frame.locals
                  f.localTags st args with
              | .error k => .fault k
              | .ok (typedArgs, argTags, locals1, lTags1, st1) =>
                match getElem? locals1 dst.localId with
                | Option.none => .fault .unsupported
                | Option.some .dead => .fault .undefined
                | Option.some _ =>
                  let caller := { f with
                    frame := { f.frame with locals := locals1 }
                    localTags := lTags1 }
                  match via with
                  | Option.none =>
                    enterCalleeTb progMeta p caller rest st1 callee calleeBody
                      typedArgs argTags dst target
                  | Option.some .prefixCount =>
                    match args, typedArgs, argTags with
                    | [.move ⟨_, []⟩], [(ty, v)], [tags] =>
                      advancePrefixCountTb progMeta p callerBody caller rest st1
                        callee calleeBody dst dstTy exit ty v tags 0 true
                    | _, _, _ => .fault .unsupported
                  | Option.some .mappedSum =>
                    match args, typedArgs, argTags with
                    | [.move ⟨_, []⟩], [(ty, v)], [tags] =>
                      startMappedSumTb progMeta p callerBody caller rest st1
                        callee calleeBody dst dstTy exit ty v tags
                    | _, _, _ => .fault .unsupported
                  | Option.some .windowsAll =>
                    evalWindowsAllTb progMeta p callerBody caller rest st1 callee
                      calleeBody args typedArgs argTags dst dstTy exit
                  | Option.some .optionMapOr =>
                    match selectOptionMapOrV2 calleeBody dstTy typedArgs with
                    | .error k => .fault k
                    | .ok (d, Option.none) =>
                      finishCallbackTb callerBody caller rest st1 dst dstTy exit d
                    | .ok (_, Option.some typed) =>
                      enterCalleeTb progMeta p caller rest st1 callee calleeBody
                        typed [.none, .none] dst target
                  | Option.some .optionMap =>
                    evalOptionMapTb progMeta p callerBody caller rest st1 callee
                      calleeBody typedArgs dst dstTy exit
                  | _ => .fault .unsupported
      | _, _ => .fault .unsupported

/-- Evaluate intra-crate call under Tree Borrows (pushing protector frame
and retagging arguments with `.fnEntry`). -/
noncomputable def evalCallTb (progMeta : TbProgramMeta) (p : Program)
    (callerBody : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (callee : DefId) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction)
    (via : Option CallVia := Option.none) :
    StepResult StateTb TerminalOut :=
  evalCallWithTb bodyCallAdmittedTb progMeta p callerBody f rest st
    callee args dst target unwind via

/-- Evaluate virtual trait-object method dispatch `TerminatorKind.vtableCall`
under Tree Borrows (`MirProfileV3Tb`), validating `&dyn`/`&mut dyn` receiver,
`VTableDesc` trait/slot/mutability, unpacking `.dynPtr recvPtr vtId` to
`.ptr recvPtr` at `vt.concreteTy`, pushing a fresh `FnEntry` protector frame
`calleeFid`, and retagging all concrete callee parameters (including `self`)
under `calleeFid`. -/
noncomputable def evalVtableCallTb (progMeta : TbProgramMeta) (p : Program)
    (callerBody : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (traitId slotIdx : Nat) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult StateTb TerminalOut :=
  match target with
  | Option.none => .fault .unsupported
  | Option.some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !dst.projection.isEmpty || !moveDefinitelyDisjoint args dst ||
        callInPlaceArgsV2 f.frame.locals args ||
        localIsIndirectV2 f.frame.locals dst.localId then .fault .unsupported
    else
      match getElem? callerBody.locals dst.localId with
      | Option.none => .fault .unsupported
      | Option.some dstTy =>
        match evalArgOperandsTb callerBody.locals f.frame.locals f.localTags st args with
        | .error k => .fault k
        | .ok (typedArgs, argTags, locals1, lTags1, st1) =>
          match getElem? locals1 dst.localId with
          | Option.none => .fault .unsupported
          | Option.some .dead => .fault .undefined
          | Option.some _ =>
            match typedArgs, argTags with
            | (.ref recvMut (.dynTrait argTid), recvVal) :: restTypedArgs,
              recvTag :: restArgTags =>
              if !Nat.beq argTid traitId then .fault .unsupported
              else match recvVal with
                | .dynPtr recvPtr vtId =>
                  let allArgTys := argTypes typedArgs
                  let allArgVals := argValues typedArgs
                  if !entryRefsValidTb { localFacts := [] } st1.mem 1 allArgTys allArgVals p.vtables then
                    .fault .undefined
                  else match getElem? p.vtables vtId with
                    | Option.none => .fault .undefined
                    | Option.some vt =>
                      if !Nat.beq vt.traitId traitId then .fault .undefined
                      else match findVTableMethodSlotV2 slotIdx vt.methods with
                        | Option.none => .fault .undefined
                        | Option.some entry =>
                          if entry.requiresMut && !Mutability.beq recvMut .mut then .fault .undefined
                          else match getElem? p.bodies entry.callee with
                            | Option.none => .fault .unsupported
                            | Option.some calleeBody =>
                              if !bodyCallAdmittedTb calleeBody ||
                                  !((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
                                    vtableDescListBeq calleeBody.vtables p.vtables) ||
                                  (bodyHasRawPtrLocalTb calleeBody &&
                                    (vtablesHaveHeapHandleTb p.vtables ||
                                      (f :: rest).any (fun fr =>
                                        match getElem? p.bodies fr.frame.defId with
                                        | Option.some b => b.locals.any tyHasHeapHandleTb
                                        | Option.none => true))) ||
                                  (calleeBody.locals.any tyHasHeapHandleTb &&
                                    (f :: rest).any (fun fr =>
                                      match getElem? p.bodies fr.frame.defId with
                                      | Option.some b => bodyHasRawPtrLocalTb b
                                      | Option.none => true)) then
                                .fault .unsupported
                              else match getElem? calleeBody.locals 0 with
                                | Option.none => .fault .unsupported
                                | Option.some retTy =>
                                  if !MirTy.beq retTy dstTy then .fault .unsupported
                                  else
                                    let calleeParamTys :=
                                      (calleeBody.locals.drop 1).take calleeBody.argumentCount
                                    let recvExpectedMut : Mutability :=
                                      if entry.requiresMut then .mut else .shared
                                    let calleeRecvTy : MirTy := .ref recvExpectedMut vt.concreteTy
                                    let restArgVals := argValues restTypedArgs
                                    let calleeTypedArgs := (calleeRecvTy, .ptr recvPtr) :: restTypedArgs
                                    let calleeArgVals := .ptr recvPtr :: restArgVals
                                    let calleeArgTags := recvTag :: restArgTags
                                    let calleeMeta := lookupBodyTbMeta entry.callee calleeBody.tbMeta progMeta.bodyMeta
                                    if !Nat.beq calleeBody.argumentCount (restArgVals.length + 1) ||
                                        !typedArgsMatchV2 calleeTypedArgs calleeParamTys ||
                                        !checkArgsMatchV2 calleeArgVals calleeParamTys then
                                      .fault .unsupported
                                    else if !entryRefsValidTb calleeMeta st1.mem 1 calleeParamTys calleeArgVals p.vtables ||
                                        !ownedTreeOkWithVTablesV2 p.vtables st1.mem calleeParamTys calleeArgVals ||
                                        ((calleeMeta.implicitWrites ||
                                            calleeParamTys.any tyReachesHeapTb ||
                                            (tyListHasDynV2 calleeParamTys && vtablesHaveHeapHandleTb p.vtables)) &&
                                          !spansPairwiseDisjoint
                                            (tbEntryValueSpans calleeMeta st1.mem 1 calleeParamTys calleeArgVals p.vtables)) then
                                      .fault .undefined
                                    else
                                      let calleeFid := st1.nextFrameId
                                      match miriBeginFrame st1.tbState calleeFid with
                                      | .err _ _ => .fault .undefined
                                      | .ok tbBegin =>
                                        let st2 := { st1 with nextFrameId := calleeFid + 1, tbState := tbBegin }
                                        match tbRetagParamsLoop calleeMeta st2 (Option.some calleeFid)
                                            1 calleeParamTys calleeArgVals calleeArgTags p.vtables with
                                        | .error k => .fault k
                                        | .ok (st3, retaggedArgTags) =>
                                          let calleeTb : FrameTb := {
                                            frameId := calleeFid
                                            frame := {
                                              defId := entry.callee, blockIdx := 0, stmtIdx := 0
                                              locals := initLocalsLoop calleeBody calleeArgVals 0 calleeBody.locals
                                              retDst? := Option.some dst, retTarget? := target
                                            }
                                            localTags := tbInitCallLocalTags calleeBody.argumentCount
                                              retaggedArgTags 0 calleeBody.locals
                                          }
                                          .step { st3 with
                                            frames := calleeTb ::
                                              { f with
                                                frame := { f.frame with locals := locals1 }
                                                localTags := lTags1 } :: rest }
                | _ => .fault .undefined
            | _, _ => .fault .unsupported

/-- Evaluate an indirect function-pointer call `TerminatorKind.callIndirect`
under Tree Borrows (`MirProfileV3Tb`), evaluating `func` then `args`, faulting
`.undefined` on forged integer or data pointers and ABI/layout mismatches,
pushing a fresh `FnEntry` protector frame `calleeFid`, and retagging all
callee parameters under `calleeFid`. -/
noncomputable def evalCallIndirectTb (progMeta : TbProgramMeta) (p : Program)
    (callerBody : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (abi : CallAbi) (func : Operand) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult StateTb TerminalOut :=
  match target with
  | Option.none => .fault .unsupported
  | Option.some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !abiAdmittedV2 abi.toAbiKind ||
        !dst.projection.isEmpty ||
        !moveDefinitelyDisjoint (func :: args) dst ||
        callInPlaceArgsV2 f.frame.locals (func :: args) ||
        localIsIndirectV2 f.frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? callerBody.locals dst.localId with
      | Option.none => .fault .unsupported
      | Option.some dstTy =>
        match evalOperandToSlotTb callerBody.locals f.frame.locals f.localTags st func with
        | .error k => .fault k
        | .ok (_, Option.none, _, _, _, _) => .fault .undefined
        | .ok (.fnPtr _, Option.some funcVal, _, locals0, lTags0, st0) =>
          match evalArgOperandsTb callerBody.locals locals0 lTags0 st0 args with
          | .error k => .fault k
          | .ok (typedArgs, argTags, locals1, lTags1, st1) =>
            match getElem? locals1 dst.localId with
            | Option.none => .fault .unsupported
            | Option.some .dead => .fault .undefined
            | Option.some _ =>
              match funcVal with
              | .scalar _ => .fault .undefined
              | .ptr fp =>
                match fp.allocId with
                | Option.none => .fault .undefined
                | Option.some 0 =>
                  match fp.offsetBytes.toNat with
                  | 0 => .fault .undefined
                  | callee + 1 =>
                    match getElem? p.bodies callee with
                    | Option.none => .fault .unsupported
                    | Option.some calleeBody =>
                      if !bodyCallAdmittedTb calleeBody ||
                          (bodyHasRawPtrLocalTb calleeBody &&
                            (f :: rest).any (fun fr =>
                              match getElem? p.bodies fr.frame.defId with
                              | Option.some b => b.locals.any tyHasHeapHandleTb
                              | Option.none => true)) ||
                          !((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
                            vtableDescListBeq calleeBody.vtables p.vtables) ||
                          (bodyHasRawPtrLocalTb calleeBody && vtablesHaveHeapHandleTb p.vtables) ||
                          (calleeBody.locals.any tyHasHeapHandleTb &&
                            (f :: rest).any (fun fr =>
                              match getElem? p.bodies fr.frame.defId with
                              | Option.some b => bodyHasRawPtrLocalTb b
                              | Option.none => true)) then
                        .fault .unsupported
                      else
                        match fnPtrAbiCheckV2 abi.toAbiKind calleeBody.abi with
                        | .error k => .fault k
                        | .ok () =>
                          let paramTys :=
                            (calleeBody.locals.drop 1).take calleeBody.argumentCount
                          match getElem? calleeBody.locals 0 with
                          | Option.none => .fault .unsupported
                          | Option.some retTy =>
                            match fnPtrSigCheckV2 retTy dstTy typedArgs paramTys with
                            | .error k => .fault k
                            | .ok () =>
                              let argVals := argValues typedArgs
                              let calleeMeta := lookupBodyTbMeta callee calleeBody.tbMeta progMeta.bodyMeta
                              if !checkArgsMatchV2 argVals paramTys then
                                .fault .unsupported
                              else if !entryRefsValidTb calleeMeta st1.mem 1 paramTys argVals p.vtables ||
                                  !ownedTreeOkWithVTablesV2 p.vtables st1.mem paramTys argVals ||
                                  ((calleeMeta.implicitWrites ||
                                      paramTys.any tyReachesHeapTb ||
                                      (tyListHasDynV2 paramTys && vtablesHaveHeapHandleTb p.vtables)) &&
                                    !spansPairwiseDisjoint
                                      (tbEntryValueSpans calleeMeta st1.mem 1 paramTys argVals p.vtables)) then
                                .fault .undefined
                              else
                                let calleeFid := st1.nextFrameId
                                match miriBeginFrame st1.tbState calleeFid with
                                | .err _ _ => .fault .undefined
                                | .ok tbBegin =>
                                  let st2 := { st1 with nextFrameId := calleeFid + 1, tbState := tbBegin }
                                  match tbRetagParamsLoop calleeMeta st2 (Option.some calleeFid)
                                      1 paramTys argVals argTags p.vtables with
                                  | .error k => .fault k
                                  | .ok (st3, retaggedArgTags) =>
                                    let calleeTb : FrameTb := {
                                      frameId := calleeFid
                                      frame := {
                                        defId := callee, blockIdx := 0, stmtIdx := 0
                                        locals := initLocalsLoop calleeBody argVals 0 calleeBody.locals
                                        retDst? := Option.some dst, retTarget? := target
                                      }
                                      localTags := tbInitCallLocalTags calleeBody.argumentCount
                                        retaggedArgTags 0 calleeBody.locals
                                    }
                                    .step { st3 with
                                      frames := calleeTb ::
                                        { f with
                                          frame := { f.frame with locals := locals1 }
                                          localTags := lTags1 } :: rest }
                | Option.some _ => .fault .undefined
              | _ => .fault .unsupported
        | .ok (_, Option.some _, _, _, _, _) => .fault .unsupported

/-- Read local 0 (`_0`) for function return under Tree Borrows. -/
noncomputable def tbReadRetLocal (st : StateTb) (retTy : MirTy) (f : FrameTb) :
    Except FaultKind (Val × TbTagVal × StateTb) :=
  match getElem? f.frame.locals 0 with
  | Option.some (.immediate (Option.some v)) =>
    .ok (v, (getElem? f.localTags 0).getD .none, st)
  | Option.some (.immediate Option.none) | Option.some .dead
  | Option.some (.partialTuple _) | Option.some (.movedEnumDiscr _) => .error .undefined
  | Option.some (.indirect mplace) =>
    match loadIndirectTb st retTy mplace (tbLookupRootTag mplace.allocId st.allocRootTags) with
    | .ok (st1, Option.some v, tv) => .ok (v, tv, st1)
    | .ok (_, Option.none, _) => .error .undefined
    | .error k => .error k
  | Option.none => .error .unsupported

/-- Propagate an active stack unwind across caller frames under Tree Borrows
(`MirProfileV3Tb`), releasing each skipped caller's `FnEntry` protectors and
deallocating its stack locals before entering the first enclosing cleanup block
or terminating the root activation with `.done (.unwound _)`. -/
noncomputable def propagateUnwindTb (p : Program) (st : StateTb) :
    List FrameTb → StepResult StateTb (TerminalOut × StateTb)
  | [] =>
    .done (.unwound (extractReturnMemoryV2 st.callerMem st.mem []),
      { st with frames := [] })
  | caller :: rest =>
    match activeFrameBody p caller.frame with
    | Option.none => .fault .unsupported
    | Option.some callerBody =>
      match getElem? callerBody.basicBlocks caller.frame.blockIdx with
      | Option.none => .fault .unsupported
      | Option.some callerBb =>
        if !Nat.beq caller.frame.stmtIdx callerBb.statements.length then
          .fault .unsupported
        else
          match releaseFoldTb st caller.pending with
          | .error k => .fault k
          | .ok st' =>
            let caller' := { caller with pending := Option.none }
            match callerBb.terminator with
            | .call _ _ _ _ uw | .callNe _ _ _ _ uw | .vtableCall _ _ _ _ _ uw
            | .callVia .optionMapOr _ _ _ _ uw
            | .callVia .windowsAll _ _ _ _ uw | .callVia .optionMap _ _ _ _ uw
            | .callVia .prefixCount _ _ _ _ uw
            | .callVia .mappedSum _ _ _ _ uw | .callIndirect _ _ _ _ _ uw =>
              match uw with
              | .cleanup tgt =>
                match getElem? callerBody.basicBlocks tgt with
                | Option.some tgtBb =>
                  if tgtBb.cleanup then
                    .step { st' with
                      frames := { caller' with
                        frame := { caller.frame with blockIdx := tgt, stmtIdx := 0 } } :: rest }
                  else .fault .unsupported
                | Option.none => .fault .unsupported
              | .terminate =>
                if p.hasLocalPanicHandler then .fault .unsupported
                else .done (.aborted (extractCallerMemory st'.callerMem st'.mem),
                  { st' with frames := caller' :: rest })
              | .unreachable => .fault .undefined
              | .continue_ =>
                match tbExitFrameAndClean st' caller.frameId caller.frame.locals with
                | .error k => .fault k
                | .ok st1 => propagateUnwindTb p st1 rest
            | _ => .fault .unsupported

/-- Panic/unwind dispatch under Tree Borrows (`MirProfileV3Tb`). The
active frame `f` records argument moves and any completed callback.
Publish it even when abort or terminate prevents a cleanup step.
On `.cleanup tgt`, its `FnEntry` protectors stay active throughout cleanup.
On `.continue_`, `tbExitFrameAndClean` releases them and deallocates its
stack locals before unwinding into `rest`. -/
noncomputable def evalUnwindPanicTb (p : Program) (body : Body) (f : FrameTb)
    (rest : List FrameTb) (st : StateTb) (unwind : UnwindAction) :
    StepResult StateTb (TerminalOut × StateTb) :=
  if p.hasLocalPanicHandler then
    .fault .unsupported
  else
    match p.panicStrategy, unwind with
    | .abort, .continue_ | .abort, .unreachable | .abort, .terminate
    | .unwind, .terminate =>
      .done (.aborted (extractCallerMemory st.callerMem st.mem),
        { st with frames := f :: rest })
    | .abort, .cleanup _ => .fault .unsupported
    | .unwind, .cleanup tgt =>
      match getElem? body.basicBlocks tgt with
      | Option.some tgtBb =>
        if tgtBb.cleanup then
          tbContinueStep (jumpToBlockTb f rest st tgt)
        else .fault .unsupported
      | Option.none => .fault .unsupported
    | .unwind, .unreachable => .fault .undefined
    | .unwind, .continue_ =>
      match tbExitFrameAndClean st f.frameId f.frame.locals with
      | .error k => .fault k
      | .ok st1 => propagateUnwindTb p st1 rest

/-- Sum adds the mapper's return value before visiting the next index.
Use the same usize truncation and inherited overflow checks as Rust.
On checked overflow the mapper has returned. Pop the mapper before
publishing a terminal state or taking the original unwind edge. See
`CallVia.mappedSum`. -/
noncomputable def resumeMappedSumTb (progMeta : TbProgramMeta) (p : Program)
    (body : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (callee : DefId) (cb : Body) (dst : Place) (dstTy : MirTy)
    (target : BasicBlockId) (unwind : UnwindAction) (pending : IteratorFoldTb)
    (value : ScalarVal) : StepResult StateTb (TerminalOut × StateTb) :=
  match pending with
  | .mapped ty cursor tag index total | .borrowedMap ty cursor tag _ index total =>
    if !checkValV2 (.scalar value) (.int .isize false) then .fault .unsupported
    else
      match truncateScalarWithHostOverflow .isize false
          (Int.ofNat (total + value.bits.toNat)) with
      | .error k => .fault k
      | .ok (next, overflow) =>
        if p.overflowChecks && overflow then
          match releaseFoldTb st (Option.some pending) with
          | .error k => .fault k
          | .ok s => evalUnwindPanicTb p body { f with pending := Option.none } rest s unwind
        else
          match pending with
          | .borrowedMap _ _ _ slot _ _ =>
            tbContinueStep (advanceBorrowedMapTb progMeta p body f rest st
              callee cb dst dstTy target ty cursor tag slot (index + 1) next.bits.toNat)
          | _ =>
            tbContinueStep (advanceMappedSumTb progMeta p body f rest st
              callee cb dst dstTy target ty cursor tag (index + 1) next.bits.toNat)
  | _ => .fault .unsupported

/-- Check the return value's ownership forest before handing it to the
caller. A primitive scalar or unit cannot contain any allocation root.
Reduce that case on the type alone, so closing a frame need not unfold
the recursively computed value to traverse an empty forest. -/
noncomputable def tbReturnOwnedTreeOk (vtables : List VTableDesc)
    (m : MemoryState) (ty : MirTy) (v : Val) : Bool :=
  match ty with
  | .bool | .int _ _ | .char | .float _ | .unit => true
  | _ => ownedTreeOkWithVTablesV2 vtables m [ty] [v]

/-- Return from callee frame to caller under Tree Borrows (forward protector
release on `f.frameId`, stack local cleanup, return tag write). -/
noncomputable def evalReturnToCallerTb (progMeta : TbProgramMeta) (p : Program)
    (body : Body) (bb : BasicBlock) (f caller : FrameTb)
    (rest : List FrameTb) (st : StateTb) : StepResult StateTb (TerminalOut × StateTb) :=
  if bb.cleanup then .fault .unsupported
  else match getElem? body.locals 0 with
  | Option.none => .fault .unsupported
  | Option.some retTy =>
    match tbReadRetLocal st retTy f with
    | .error k => .fault k
    | .ok (retVal, retTag, st1) =>
      match tbExitFrameAndClean st1 f.frameId f.frame.locals with
      | .error k => .fault k
      | .ok st2 =>
        let retMeta := lookupBodyTbMeta f.frame.defId body.tbMeta progMeta.bodyMeta
        if !entryRefsValidTb retMeta st2.mem 0 [retTy] [retVal] p.vtables ||
            !spansPairwiseDisjoint
              (tbEntryValueSpans retMeta st2.mem 0 [retTy] [retVal]
                p.vtables) ||
            !tbReturnOwnedTreeOk p.vtables st2.mem retTy retVal then
          .fault .undefined
        else
          match tbReborrowVal st2 Option.none .default_ false retTy retVal retTag
              (lookupLocalFacts 0 retMeta.localFacts) (lookupPointeeSize 0 retMeta.pointeeSizes)
              p.vtables retMeta.structFieldFacts with
          | .error k => .fault k
          | .ok (st2', retTag') =>
            match f.frame.retDst?, f.frame.retTarget?, activeFrameBody p caller.frame with
            | Option.some dst, Option.some t, Option.some callerBody =>
              match getElem? callerBody.basicBlocks caller.frame.blockIdx,
                  getElem? callerBody.locals dst.localId with
              | Option.some callerBb, Option.some dstTy =>
                if !Nat.beq caller.frame.stmtIdx callerBb.statements.length ||
                    !dst.projection.isEmpty then .fault .unsupported
                else
                  match caller.pending with
                  | Option.some pending =>
                    match callerBb.terminator, retVal with
                    | .callVia .prefixCount callee _ _ _ _, .bool keep =>
                      if !Nat.beq callee f.frame.defId then .fault .unsupported
                      else match pending with
                        | .zipPrefix ty cursor tag i _ =>
                          match releaseFoldTb st2' caller.pending with
                          | .error k => .fault k
                          | .ok st3 =>
                            tbContinueStep (advancePrefixCountTb progMeta p callerBody
                              caller rest st3 callee body dst dstTy t ty cursor tag
                              (if keep then i + 1 else i) keep)
                        | _ => .fault .unsupported
                    | .callVia .mappedSum callee _ _ _ uw, .scalar v =>
                      if !Nat.beq callee f.frame.defId then .fault .unsupported
                      else
                        resumeMappedSumTb progMeta p callerBody caller rest st2'
                          callee body dst dstTy t uw pending v
                    | .callVia .windowsAll callee _ _ _ _, .bool b =>
                      if !Nat.beq callee f.frame.defId then .fault .unsupported
                      else
                        tbContinueStep (advanceWindowsTb progMeta p callerBody
                          caller rest st2' callee body dst dstTy t pending b)
                    | _, _ => .fault .unsupported
                  | Option.none =>
                    let resRes : Except FaultKind Val :=
                      match callerBb.terminator, retVal with
                      | .call _ _ _ _ _, _ | .callVia .optionMapOr _ _ _ _ _, _ => .ok retVal
                      | .callNe _ _ _ _ _, .bool b => .ok (.bool !b)
                      | .callVia .optionMap _ _ _ _ _, _ =>
                        wrapMapOptionTb dstTy (Option.some retVal)
                      | .vtableCall _ _ _ _ _ _, _ => .ok retVal
                      | .callIndirect _ _ _ _ _ _, _ => .ok retVal
                      | _, _ => .error .unsupported
                    match resRes with
                    | .error k => .fault k
                    | .ok resVal =>
                      match writePlaceTb callerBody.locals caller.frame.locals caller.localTags
                          st2' dst dstTy resVal retTag' with
                      | .error k => .fault k
                      | .ok (locals3, lTags3, st3) =>
                        .step { st3 with
                          frames := { caller with
                            frame := { caller.frame with blockIdx := t, stmtIdx := 0, locals := locals3 }
                            localTags := lTags3 } :: rest }
              | _, _ => .fault .unsupported
            | _, _, _ => .fault .unsupported

/-- Execute `TerminatorKind.unwindResume` under Tree Borrows (`MirProfileV3Tb`):
requires `bb.cleanup`, `p.panicStrategy = .unwind`, and
`p.hasLocalPanicHandler = false`, releases `f`'s protectors and stack locals
via `tbExitFrameAndClean`, and propagates unwind into `rest`. -/
noncomputable def evalUnwindResumeTb (p : Program) (bb : BasicBlock)
    (f : FrameTb) (rest : List FrameTb) (st : StateTb) :
    StepResult StateTb (TerminalOut × StateTb) :=
  if !bb.cleanup || p.hasLocalPanicHandler then
    .fault .unsupported
  else
    match p.panicStrategy with
    | .abort => .fault .unsupported
    | .unwind =>
      match tbExitFrameAndClean st f.frameId f.frame.locals with
      | .error k => .fault k
      | .ok st1 => propagateUnwindTb p st1 rest

/-- Free the full allocation including spare capacity through the stored
buffer tag. "self.alloc.deallocate(ptr, layout)" follows destruction of
the initialized prefix. Never free a dangling zero-capacity handle.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/raw_vec/mod.rs:872-879. -/
noncomputable def tbFreeBuffer (st : StateTb) (p : PtrVal) (tv : TbTagVal)
    (size : Nat) : Except FaultKind StateTb :=
  if Nat.beq size 0 then .ok st
  else match p.allocId with
    | Option.none => .error .undefined
    | Option.some aid =>
      match tbDeallocationAccess st aid (tbExtractPtrTag? tv) size with
      | .error k => .error k
      | .ok st1 =>
        match retireHeapBuffer st1.mem p with
        | .error k => .error k
        | .ok m => .ok { st1 with mem := m }

/-- Only the Owned payload has drop glue. The outer vector stays live
while we read each initialized Cow and free its owned allocation.
"ptr::drop_in_place(ptr::slice_from_raw_parts_mut(self.as_mut_ptr(), self.len))"
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/mod.rs:4287-4293. -/
noncomputable def tbDropByteCows (elem : MirTy) (aid stride : Nat)
    (tag : Option Nat) : Nat → Nat → StateTb → Except FaultKind StateTb
  | 0, _, st => .ok st
  | n + 1, off, st =>
    match loadIndirectTb st elem ⟨aid, off⟩ tag with
    | .error k => .error k
    | .ok (st1, Option.some (.adtVal 0 _), _) =>
      tbDropByteCows elem aid stride tag n (off + stride) st1
    | .ok (st1, Option.some (.adtVal 1 (.tuple [.vec p cap _])),
        .some (.seq [tv])) =>
      match tbFreeBuffer st1 p tv cap.toNat with
      | .error k => .error k
      | .ok st2 => tbDropByteCows elem aid stride tag n (off + stride) st2
    | .ok _ => .error .unsupported

/-- Only a byte Cow can own a second allocation. A consuming iterator
over pairs of references also frees the original vector. Its remaining
elements have no glue ("ptr::drop_in_place(guard.0.as_raw_mut_slice());").
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/into_iter.rs:542-557. -/
noncomputable def tbDropVector (st : StateTb) (elem : MirTy)
    (p : PtrVal) (cap len : UInt64) (tv : TbTagVal) : Except FaultKind StateTb :=
  match ownedValidInMem st.mem true (.vec elem) (.vec p cap len),
      layoutOfTyV2 elem with
  | .error k, _ => .error k
  | _, Option.none => .error .unsupported
  | .ok (), Option.some lay =>
    let size := lay.size * cap.toNat
    if !tyNeedsDropV2 elem || Nat.beq len.toNat 0 then tbFreeBuffer st p tv size
    else if !isByteCow elem then .error .unsupported
    else match p.allocId with
      | Option.none => .error .undefined
      | Option.some aid =>
        match tbDropByteCows elem aid lay.size (tbExtractPtrTag? tv) len.toNat 0 st with
        | .error k => .error k
        | .ok st1 => tbFreeBuffer st1 p tv size

mutual
  /-- Drop in field order and select only the active enum payload.
  Local user destructors execute as captured calls before this glue. -/
  noncomputable def tbDropOwner (st : StateTb) :
      MirTy → Val → TbTagVal → Except FaultKind StateTb
    | .vec e, .vec p cap len, tv => tbDropVector st e p cap len tv
    | .struct_ _ fs, .tuple vs, .seq ts => tbDropFields st fs vs ts
    | .adtEnum _ vs, .adtVal i v, .some tv => tbDropVariant st vs i v tv
    | t, _, _ => if tyNeedsDropV2 t then .error .unsupported else .ok st

  noncomputable def tbDropFields (st : StateTb) :
      List MirTy → List Val → List TbTagVal → Except FaultKind StateTb
    | t :: fs, v :: vs, tv :: ts =>
      match tbDropOwner st t v tv with
      | .error k => .error k
      | .ok st1 => tbDropFields st1 fs vs ts
    | [], [], [] => .ok st
    | _, _, _ => .error .unsupported

  noncomputable def tbDropVariant (st : StateTb) :
      List MirTy → Nat → Val → TbTagVal → Except FaultKind StateTb
    | t :: _, 0, v, tv => tbDropOwner st t v tv
    | _ :: ts, i + 1, v, tv => tbDropVariant st ts i v tv
    | [], _, _, _ => .error .unsupported
end

/-- Evaluate non-call terminator under Tree Borrows: handles root `.return_`
(releasing `FnEntry` protectors), `.unwindResume`, `.assert`, and `.coreCall`
(TB tag propagation + unwind/cleanup propagation), delegating remaining
terminators to `evalTerminatorV2` after TB operand checks. -/
noncomputable def evalTerminatorTb (p : Program) (tmeta : TbTypeMeta)
    (body : Body) (bb : BasicBlock) (f : FrameTb) (rest : List FrameTb)
    (st : StateTb) (panicStrategy : PanicStrategy)
    (hasLocalPanicHandler overflowChecks : Bool) :
    StepResult StateTb (TerminalOut × StateTb) :=
  let liftV2Step (st' : StateTb) (lTags' : List TbTagVal) (clearDst : Option LocalId) :
      StepResult StateTb (TerminalOut × StateTb) :=
    match evalTerminatorV2 body bb f.frame st.mem st.callerMem panicStrategy
        hasLocalPanicHandler overflowChecks with
    | .fault k => .fault k
    | .done _ => .fault .unsupported
    | .step s' =>
      match s'.frames with
      | [frame'] =>
        let lTags2 :=
          match clearDst with
          | Option.some did => (setElem? lTags' did .none).getD lTags'
          | Option.none => lTags'
        .step { st' with
          mem := s'.mem, frames := { f with frame := frame', localTags := lTags2 } :: rest }
      | _ => .fault .unsupported
  match bb.terminator with
  | .return_ =>
    if bb.cleanup then .fault .unsupported
    else
      match getElem? body.locals 0 with
      | Option.none => .fault .unsupported
      | Option.some retTy =>
        match tbReadRetLocal st retTy f with
        | .error k => .fault k
        | .ok (retVal, retTag, st1) =>
          match tbExitFrameAndClean st1 f.frameId f.frame.locals with
          | .error k => .fault k
          | .ok st2 =>
            if hasEscapingRodataPtr st2.callerMem st2.mem retTy retVal then
              .fault .unsupported
            else if !refsStayInCallerMem st2.callerMem retTy retVal ||
                !entryRefsValidTb tmeta st2.mem 0 [retTy] [retVal] body.vtables ||
                !spansPairwiseDisjoint
                  (tbEntryValueSpans tmeta st2.mem 0 [retTy] [retVal]
                    body.vtables) ||
                !tbReturnOwnedTreeOk body.vtables st2.mem retTy retVal then
              .fault .undefined
            else
              match tbReborrowVal st2 Option.none .default_ false retTy retVal
                  retTag (lookupLocalFacts 0 tmeta.localFacts)
                  (lookupPointeeSize 0 tmeta.pointeeSizes) body.vtables tmeta.structFieldFacts with
              | .error k => .fault k
              | .ok (st3, _) =>
                .done (.returned
                  ⟨retVal, extractReturnMemoryV2 st2.callerMem st2.mem f.frame.locals⟩,
                  { st3 with frames := [] })
  | .unwindResume => evalUnwindResumeTb p bb f rest st
  | .assert d expected msg target unwind =>
    match evalPrimitiveOperandTb body.locals f.frame.locals f.localTags st d with
    | .error k => .fault k
    | .ok (condVal, locals1, lTags1, st1) =>
      match condVal with
      | .bool b =>
        let f1 : FrameTb := {
          f with frame := { f.frame with locals := locals1 }, localTags := lTags1
        }
        if b == expected then
          tbContinueStep (jumpToBlockTb f1 rest st1 target)
        else if assertMsgMayPanicV2 msg overflowChecks then
          evalUnwindPanicTb p body f1 rest st1 unwind
        else
          .fault .unsupported
      | _ => .fault .unsupported
  | .coreCall op args dst (Option.some target) unwind =>
    if !dst.projection.isEmpty ||
        !coreCallOperandsAdmittedV2 f.frame.locals op args dst then
      .fault .unsupported
    else if !moveDefinitelyDisjoint args dst ||
        callInPlaceArgsV2 f.frame.locals args ||
        localIsIndirectV2 f.frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId with
      | Option.none => .fault .unsupported
      | Option.some dstTy =>
        match evalArgOperandsTb body.locals f.frame.locals f.localTags st args with
        | .error k => .fault k
        | .ok (typedArgs, argTags, locals1, lTags1, st1) =>
          match getElem? locals1 dst.localId with
          | Option.none => .fault .unsupported
          | Option.some .dead => .fault .undefined
          | Option.some _ =>
            match tbCoreRecvFacts tmeta args typedArgs with
            | .error k => .fault k
            | .ok recvFacts =>
            let (out, resTag, st2) :=
              execCoreCallTb tmeta dst.localId recvFacts st1 op typedArgs
                argTags dstTy body.vtables
            match out with
            | .fault k => .fault k
            | .panicked =>
              let moved :=
                { f with frame := { f.frame with locals := locals1 }, localTags := lTags1 }
              match op with
              | .arcCloneBytes =>
                -- Refcount overflow aborts directly after the atomic
                -- increment, regardless of the program's unwind policy.
                .done (.aborted (extractCallerMemory st2.callerMem st2.mem),
                  { st2 with frames := moved :: rest })
              | _ => evalUnwindPanicTb p body moved rest st2 unwind
            | .ok resVal mem2 =>
              match writePlaceTb body.locals locals1 lTags1 { st2 with mem := mem2 }
                  dst dstTy resVal resTag with
              | .error k => .fault k
              | .ok (locals2, lTags2, st3) =>
                tbContinueStep (jumpToBlockTb
                  { f with
                    frame := { f.frame with locals := locals2 }
                    localTags := lTags2 }
                  rest st3 target)
  | .coreCall .panicAbort args dst Option.none unwind =>
    if !dst.projection.isEmpty || callInPlaceArgsV2 f.frame.locals args then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId, getElem? f.frame.locals dst.localId with
      | Option.some .never, Option.some (.immediate _)
      | Option.some .never, Option.some (.indirect _) =>
        match evalArgOperandsTb body.locals f.frame.locals f.localTags st args with
        | .error k => .fault k
        | .ok (typedArgs, argTags, locals1, lTags1, st1) =>
          match tbCoreRecvFacts tmeta args typedArgs with
          | .error k => .fault k
          | .ok recvFacts =>
            let tbCheck : Except FaultKind StateTb :=
              match typedArgs, argTags with
              | [(.ref .shared .str, .slicePtr p len)], t0 :: _ =>
                match tbBeginTransientSliceCall tmeta recvFacts st1
                    (.ref .shared .str) (.slicePtr p len) t0 with
                | .error k => .error k
                | .ok (fid, st2, selfTag) =>
                  match tbAccessMem st2 p.allocId (tbExtractPtrTag? selfTag)
                      p.offsetBytes.toNat len.toNat .read with
                  | .error k => .error k
                  | .ok st3 =>
                    match miriExitCallFrame st3.mem st3.tbState fid with
                    | .err _ _ => .error .undefined
                    | .ok tbEnd => .ok { st3 with tbState := tbEnd }
              | _, _ => .ok st1
            match tbCheck with
            | .error k => .fault k
            | .ok st2 =>
              match validatePanicAbortArgs st2.mem typedArgs with
              | .error k => .fault k
              | .ok () =>
                evalUnwindPanicTb p body
                  { f with frame := { f.frame with locals := locals1 }, localTags := lTags1 }
                  rest st2 unwind
      | _, _ => .fault .unsupported
  | .goto _ | .unreachable => liftV2Step st f.localTags Option.none
  | .switchInt d _ =>
    match evalPrimitiveOperandTb body.locals f.frame.locals f.localTags st d with
    | .error k => .fault k
    | .ok (_, _, lTags1, st1) => liftV2Step st1 lTags1 Option.none
  | .sysrootCall op args dst (Option.some target) unwind =>
    if !dst.projection.isEmpty || localIsIndirectV2 f.frame.locals dst.localId ||
        !moveDefinitelyDisjoint args dst || callInPlaceArgsV2 f.frame.locals args then
      .fault .unsupported
    else if !sysrootCallTargetAdmittedV2 body (sysrootNumBody op) args dst
        (Option.some target) unwind panicStrategy then
      .fault .unsupported
    else
      match evalArgOperandsTb body.locals f.frame.locals f.localTags st args with
      | .error k => .fault k
      | .ok (_, _, _, lTags1, st1) => liftV2Step st1 lTags1 (Option.some dst.localId)
  | .drop place target _ =>
    -- Consume only the initialized owner or its elaborated Vec field.
    -- The remaining fields (including lifetime guards with user Drop)
    -- stay live. This glue cannot observe its stack slot after the
    -- read, so use the move path for the same deinitialization, tag
    -- removal and stack accesses. Only the glue frees heap storage.
    match place.projection with
    | [] | [.field _ (.vec _)] =>
      match readPlaceTb body.locals f.frame.locals f.localTags st true place with
      | .error k => .fault k
      | .ok (_, Option.none, _, _, _, _) => .fault .unsupported
      | .ok (ty, Option.some v, tv, ls, ts, st1) =>
        if !isBufferOwnerTb ty then .fault .unsupported
        else match tbDropOwner st1 ty v tv with
          | .error k => .fault k
          | .ok st2 =>
            let f1 := { f with frame := { f.frame with locals := ls }, localTags := ts }
            tbContinueStep (jumpToBlockTb f1 rest st2 target)
    | _ => .fault .unsupported
  | .callVia _ _ _ _ _ _ | .vtableCall _ _ _ _ _ _
  | .callIndirect _ _ _ _ _ _ | .osSync _ _ _ _ _
  | .coreCall _ _ _ Option.none _
  | .sysrootCall _ _ _ Option.none _ | .call _ _ _ _ _ | .callNe _ _ _ _ _
  | .unsupported => .fault .unsupported

end Trusted.MirSemantics

end
