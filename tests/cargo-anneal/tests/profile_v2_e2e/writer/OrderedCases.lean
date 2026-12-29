-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AdapterRun

namespace AdapterRun
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

private def empty : Query := { args := [], callerMem := ⟨[]⟩ }
private def absent := Val.adtVal 0 (.tuple [])

-- Inspect the receiver types in compare_position, seek_to and prepare.
-- The dedicated Tree Borrows rules constrain mutability. Only the
-- ordinary profile can use a native option of a cursor reference.
private noncomputable def cursorLoans : Bool :=
  match Trusted.MirSemantics.getElem? Captured.body_179.locals 53,
      Trusted.MirSemantics.getElem? Captured.body_478.locals 6,
      Trusted.MirSemantics.getElem? Captured.body_505.locals 20 with
  | some (.ref .mut zip), some (.ref .mut env), some (.ref .shared opt) =>
    isPathZip zip && isPrivateIteratorTy zip && !isScalarIteratorState zip &&
    isSupportedTbLocalTy (.ref .mut zip) &&
    !isSupportedTbLocalTy (.ref .shared zip) &&
    isSeekEnv env && isSupportedTbLocalTy env &&
    isSupportedTbLocalTy (.ref .mut env) &&
    !isSupportedTbLocalTy (.ref .shared env) &&
    match opt with
    | .option (.ref .shared t) =>
      isReadCursor t && isSupportedV2LocalTy (.ref .shared opt) &&
      !isSupportedTbLocalTy (.ref .shared opt)
    | _ => isCursorOption opt && isSupportedTbLocalTy (.ref .shared opt) &&
      !isSupportedTbLocalTy (.ref .mut opt)
  | _, _, _ => false

example : cursorLoans = true := by redb_kernel_refl

-- The two derived Default implementations construct an empty deque
-- and byte arena, and an unpositioned cursor with no queued removals
-- or pending inserts. Empty Vec pointers retain their alignment.
example : invoke 8 empty = some (.returned ⟨.tuple [
    .tuple [.vec (danglingAligned 3) 0 0, usizeScalarVal 0],
    .vec (danglingAligned 0) 0 0], empty.callerMem⟩) :=
  by redb_kernel_refl

example : invoke 9 empty = some (.returned ⟨.tuple [
    absent, .vec (danglingAligned 3) 0 0, .bool false, .bool false,
    absent, .optionVal none], empty.callerMem⟩) :=
  by redb_kernel_refl

-- Branch::into_parts is the mapping function for removing a leaf.
-- Its input carries a page token and a path index. Neither is copied
-- from another frame or turned into an empty sentinel.
private noncomputable def frame := Val.tuple [
  .bytes (List.replicate 32 (.init 74 none)), usizeScalarVal 13]

example : invoke 169 { empty with args := [frame] } =
    some (.returned ⟨frame, empty.callerMem⟩) :=
  by redb_kernel_refl

private def word := MirTy.int .isize false
private def slot : PtrVal := ptr 5
private def vec (n : UInt64) := Val.vec slot 4 n

private noncomputable def memory (header : Val) (words : List Nat) :=
  entryMemoryWithCaller ⟨[
    ⟨4, 3, .mut, encode (.vec word) header, true⟩,
    ⟨5, 3, .mut, words.flatMap (fun v => encode word (usizeScalarVal v)), true⟩]⟩

private noncomputable def mem := memory (vec 4) [7, 5, 3, 1]
private noncomputable def cleared := memory (vec 0) [7, 5, 3, 1]

example : execIndexVectorV2 mem .vecClearWord word (ptr 4) .unit =
    .ok (.unit, cleared) := by redb_kernel_refl

example : execIndexVectorV2 cleared .vecIsEmpty word (ptr 4) .bool =
    .ok (.bool true, cleared) := by redb_kernel_refl

example : execIndexVectorV2 mem .vecTakeWord word (ptr 4) (.vec word) =
    .ok (vec 4, memory (.vec (danglingAligned 3) 0 0) [7, 5, 3, 1]) :=
  by redb_kernel_refl

-- In a backwards batch, reverse only the occupied prefix and do
-- not touch the unpaired center or spare words.
private noncomputable def reverse (n : UInt64) :=
  execCoreContractOpOutcome mem .sliceReverseWord
    [(.ref .mut (.slice word), .slicePtr slot n)] .unit

example : reverse 0 = .ok .unit mem := by redb_kernel_refl
example : reverse 1 = .ok .unit mem := by redb_kernel_refl
example : reverse 3 = .ok .unit (memory (vec 4) [3, 5, 7, 1]) :=
  by redb_kernel_refl
example : reverse 4 = .ok .unit (memory (vec 4) [1, 3, 5, 7]) :=
  by redb_kernel_refl
example : reverse 5 = .fault .undefined := by redb_kernel_refl

-- CursorPosition::into_parts maps each initialized path slot,
-- keeping its order, capacity and spare storage. Check the tuple
-- layout on return, independent of the frame layout on entry.
private noncomputable def position : Val :=
  .tuple [.vec (ptr 5) 3 2, .tuple [
    .bytes (List.replicate 32 (.init 17 none)), usizeScalarVal 2, usizeScalarVal 6]]

private noncomputable def pathMemory (i : Nat) : CallerMemory :=
  let entries := match Trusted.MirSemantics.getElem? Captured.body_211.locals i with
    | some (.struct_ _ [.vec elem, _]) =>
      let entry := fun n => encode elem (.tuple [
        .bytes (List.replicate 32 (.init n none)), usizeScalarVal n.toNat])
      entry 74 ++ entry 58 ++ List.replicate 40 .uninit
    | _ => []
  ⟨[⟨5, 3, .mut, entries, true⟩]⟩

example : invoke 211 ⟨[position], pathMemory 1⟩ =
    some (.returned ⟨position, pathMemory 0⟩) :=
  by redb_kernel_refl

-- Use the receiver type from check_pending_removals. The cursor
-- borrows a header, an allocator, a release vector and a tracker.
-- The tracker's Arc has one strong reference and the implicit weak
-- reference. The service and page tokens stay opaque.
private noncomputable def cursorMemory (header pos : Val) (last : Option Nat)
    (reserved : Option UInt64 := none) (overlap : Bool := false)
    : CallerMemory :=
  let count := encode (.int .isize false) (usizeScalarVal 1)
  let indexes := match last with
    | some index => encode (.int .isize false) (usizeScalarVal index)
    | none => List.replicate 8 .uninit
  let removed := Val.vec (ptr 10) 1 (if last.isSome then 1 else 0)
  let state := Val.tuple [pos, removed, .bool false, .bool false, absent, .optionVal none]
  let release := match reserved with
    | none => Val.vec (danglingAligned 2) 0 0
    | some n => Val.vec (ptr 11) 1 n
  let allocId := if overlap then 4 else 5
  let cursor := Val.tuple [.ptr (ptr 4), .ptr (ptr allocId), .ptr (ptr 6), .ptr (ptr 7),
    state, .unit, .unit, .tuple [.unit]]
  match Trusted.MirSemantics.getElem? Captured.body_192.locals 1 with
    | some (.ref _ (ty@(.struct_ _ (.ref _ root :: .ref _ alloc ::
        .ref _ free :: .ref _ tracker :: _)))) =>
      CallerMemory.mk [
        ⟨4, 4, .mut, if overlap then List.replicate 80 (.init 0 none)
          else encode root header, true⟩,
        ⟨5, 3, .shared, encode alloc (.bytes (List.replicate 24 (.init 8 none))), true⟩,
        ⟨6, 3, .mut, encode free release, true⟩,
        ⟨7, 3, .shared, encode tracker (.tuple [.ptr (ptr 8)]), true⟩,
        ⟨8, 3, .mut, count ++ count ++ List.replicate 48 (.init 1 none), true⟩,
        ⟨9, 3, .mut, encode ty cursor, true⟩,
        ⟨10, 3, .mut, indexes, true⟩,
        ⟨11, 2, .mut, List.replicate 12 (.init 0 none), true⟩]
    | _ => ⟨[]⟩

-- Pending removals constrain the direction in which a gap can
-- move. Borrow the actual cursor with a gap at index two.
private noncomputable def gapQuery (back : Bool) (last : Option Nat) : Query :=
  let page := Val.tuple [
    .scalar ⟨.i32, false, BitVec.ofNat 128 3⟩,
    .scalar ⟨.i32, false, BitVec.ofNat 128 12⟩,
    .scalar ⟨.i8, false, BitVec.ofNat 128 0⟩]
  let header := Val.adtVal 1 (.tuple [.tuple [page,
    .scalar ⟨.i128, false, BitVec.ofNat 128 999⟩,
    .scalar ⟨.i64, false, BitVec.ofNat 128 6⟩]])
  let dir := match Trusted.MirSemantics.getElem? Captured.body_192.locals 2 with
    | some (.enum e) => Val.enumVal e (if back then 1 else 0)
    | _ => Val.unit
  let tip := Val.tuple [
    .bytes (List.replicate 32 (.init 17 none)), usizeScalarVal 2, usizeScalarVal 6]
  let pos := Val.adtVal 1 (.tuple [.tuple [.vec (danglingAligned 3) 0 0, tip]])
  ⟨[.ptr (ptr 9), dir], cursorMemory header pos last⟩

private noncomputable def checkedGap (back : Bool) (last : Option Nat) :=
  invoke 192 (gapQuery back last)

private noncomputable def passed (back : Bool) (last : Option Nat) :=
  some (TerminalOut.returned ⟨.unit, (gapQuery back last).callerMem⟩)

example : checkedGap false none = passed false none := by redb_kernel_refl

example : checkedGap false (some 1) = passed false (some 1) := by redb_kernel_refl

example : checkedGap true (some 2) = passed true (some 2) := by redb_kernel_refl

example : checkedGap false (some 2) =
    some (.aborted (gapQuery false (some 2)).callerMem) :=
  by redb_kernel_refl

-- latch_errors borrows exactly the owned Result that it returns.
-- Treating its shared temporary as an ordinary scalar loan would
-- also allow unrelated shared references to boxed error payloads.
private noncomputable def status :=
  match Trusted.MirSemantics.getElem? Captured.body_173.locals 5 with
  | some ty => ty
  | none => MirTy.unit

example : isStatusRef status = true := by redb_kernel_refl

example : isSupportedV2LocalTy status = false := by redb_kernel_refl

example : transactionLocals 2 Captured.body_173.locals = true :=
  by redb_kernel_refl

example : transactionLocals 1 Captured.body_173.locals = false :=
  by redb_kernel_refl

example : transactionLocalsWith isServiceBufferTb 2
    (.unit :: Captured.body_173.locals.tail) = false := by redb_kernel_refl

private noncomputable def editReceiver :=
  match Trusted.MirSemantics.getElem? Captured.body_192.locals 1 with
  | some (.ref .shared ty) => ty
  | _ => MirTy.unit

-- Reading a field of a cursor and moving its callback are distinct
-- from transferring the four live loans as one unprojected value.
example : isTxnRecord editReceiver = true := by redb_kernel_refl

example : unsupportedLocalReadV2 true editReceiver = true := by redb_kernel_refl

example : unsupportedLocalReadV2 false editReceiver = true := by redb_kernel_refl

-- Use the actual latch body. It must set only the error flag and
-- return the same Result, without touching the path or resolver.
private noncomputable def latchMemory (failed : Bool) : CallerMemory :=
  match Trusted.MirSemantics.getElem? Captured.body_173.locals 1 with
  | some (.ref .mut (ty@(.struct_ _ [_, _, _, _, .enum hint, _, _, _]))) =>
    let zero : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 0⟩
    let root := Val.tuple [zero, zero, .scalar ⟨.i8, false, BitVec.ofNat 128 0⟩]
    let cursor := Val.tuple [root, .vec (danglingAligned 3) 0 0, absent,
      .bytes (List.replicate 8 (.init 5 none)), .enumVal hint 0, .bool failed,
      .unit, .unit]
    ⟨[⟨5, 3, .mut, encode ty cursor, true⟩]⟩
  | _ => ⟨[]⟩

private noncomputable def latch (v : Val) :=
  invoke 173 ⟨[.ptr (ptr 5), v], latchMemory false⟩

private def success := Val.adtVal 0 (.tuple [.bool true])
private def failure := Val.adtVal 1 (.tuple [.adtVal 3 (.tuple [])])

example : latch success = some (.returned ⟨success, latchMemory false⟩) :=
  by redb_kernel_refl

example : latch failure = some (.returned ⟨failure, latchMemory true⟩) :=
  by redb_kernel_refl

-- An opaque error variant cannot be manufactured from a unit value.
private noncomputable def malformed : Query :=
  ⟨[.ptr (ptr 5), .adtVal 1 (.tuple [.adtVal 2 (.tuple [.unit])])],
    latchMemory false⟩

example : checkArgsMatchV2 malformed.args
    ((Captured.body_173.locals.drop 1).take 2) = false := by redb_kernel_refl

-- Invalid arguments fail before execution. Neither the fuel bound
-- nor a later fault can satisfy this check.
private noncomputable def initMalformed : Except FaultKind Unit :=
  let p := { Captured.program with entryDefId := 173 }
  if Nat.beq p.mirProfileVersion 2 then
    match initStateV2 p malformed with
    | .error k => .error k
    | .ok _ => .ok ()
  else
    match initStateTbWith p progMeta malformed with
    | .error k => .error k
    | .ok _ => .ok ()

example : initMalformed = .error .unsupported := by redb_kernel_refl

-- A table with interior mutability in its root or release elements
-- cannot stand in for the captured two-service receiver.
private noncomputable def table (cell : Nat) :=
  match Trusted.MirSemantics.getElem? Captured.body_413.locals 1 with
  | some (.ref _ (.struct_ l [a, b, root, queue, .vec e, tracker, u, v])) =>
    MirTy.struct_ l [a, b, if cell = 1 then .unsafeCell root else root,
      queue, .vec (if cell = 2 then .unsafeCell e else e), tracker, u, v]
  | _ => MirTy.unit

example : isTableOwner (table 0) = true := by redb_kernel_refl
example : isTableOwner (table 1) = false := by redb_kernel_refl
example : isTableOwner (table 2) = false := by redb_kernel_refl

-- The Result::and_then callback owns a unique reborrow. Check
-- its type in pop_first, then execute both callbacks
-- on an empty cursor. They must return Ok(None) without a service
-- call and without modifying the borrowed state.
private noncomputable def editEnv :=
  match Trusted.MirSemantics.getElem? Captured.body_413.locals 15 with
  | some ty => ty
  | none => MirTy.unit

example : unsupportedLocalReadV2 true editEnv = false := by redb_kernel_refl

example : unsupportedLocalReadV2 false editEnv = true := by redb_kernel_refl

-- Reserve a whole page-number slot. A second visit to the same
-- release vector through the nested owner walk would reject both
-- cases. A borrowed allocator may not overlap the root and a
-- shared byte slice may not overlap spare release capacity.
private noncomputable def loans (wrapped : Bool) (len : UInt64)
    (overlap : Bool := false) (spare : Bool := false) :=
  let m := entryMemoryWithCaller (cursorMemory absent absent none (some len) overlap)
  let args := if spare then [MirTy.ref .shared (.slice (.int .i8 false))] else []
  let ts := (if wrapped then editEnv else MirTy.ref .mut editReceiver) :: args
  let bytes := if spare then [Val.slicePtr (ptr 11) 12] else []
  let vs := (if wrapped then Val.tuple [.ptr (ptr 9)] else Val.ptr (ptr 9)) :: bytes
  let a := spansPairwiseDisjoint (valueAccessSpansList m ts vs)
  let b := spansPairwiseDisjoint (tbEntryValueSpans {} m 1 ts vs)
  (refsValidInMemList m ts vs, entryRefsValidTb {} m 1 ts vs, a, b)

example : loans false 0 = (true, true, true, true) := by redb_kernel_refl
example : loans true 0 = (true, true, true, true) := by redb_kernel_refl
example : loans false 1 = (true, true, true, true) := by redb_kernel_refl
example : loans true 1 = (true, true, true, true) := by redb_kernel_refl
example : loans false 0 true = (true, true, false, false) := by redb_kernel_refl
example : loans true 0 true = (true, true, false, false) := by redb_kernel_refl
example : loans false 0 false true = (true, true, false, false) := by redb_kernel_refl
example : loans true 0 false true = (true, true, false, false) := by redb_kernel_refl

private noncomputable def emptyCursor : Query :=
  ⟨[.tuple [.ptr (ptr 9)], .unit], cursorMemory absent absent none⟩

private noncomputable def emptyPop :=
  some (TerminalOut.returned ⟨.adtVal 0 (.tuple [absent]), emptyCursor.callerMem⟩)

-- The two directions both return Ok(None) on an empty cursor.
-- Check the callee used by the invoked closure so that exercising
-- one endpoint twice cannot stand in for testing both endpoints.
private noncomputable def pop (id : Nat) :
    Option (Nat × Option TerminalOut) := do
  let body ← Trusted.MirSemantics.getElem? Captured.program.bodies id
  let block ← Trusted.MirSemantics.getElem? body.basicBlocks 0
  let .call target _ _ _ _ := block.terminator | none
  some (target, invoke id emptyCursor 140)

example : pop 412 = some (411, emptyPop) := by redb_kernel_refl

example : pop 415 = some (414, emptyPop) := by redb_kernel_refl

private def leafOption (leaf : MirTy) : MirTy :=
  .adtEnum ⟨7111, 32, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨7112, 32, 3, []⟩ [], .struct_ ⟨7113, 32, 3, [8]⟩ [leaf]]
private def pathLeaf : MirTy :=
  let word := MirTy.int .isize false
  let page := MirTy.opaqueHandle ⟨7114, 8, 3, []⟩
  .struct_ ⟨7115, 24, 3, [0, 8, 16]⟩ [page, word, word]

private def pathResult (n : Nat) (ok : MirTy) : MirTy :=
  .adtEnum ⟨7116, n, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨7117, n, 3, [8]⟩ [ok],
      .struct_ ⟨7118, n, 3, [8]⟩ [.vec (.int .i8 false)]]

-- The Err arm transfers the vector and its tag. An initialized
-- header is insufficient when the allocation is missing.
private noncomputable def mapError (v : Val) :=
  let st : StateTb := {
    frames := [], nextFrameId := 1, nextTag := 1,
    allocRootTags := [], memTags := [], mem := MemoryState.empty,
    tbState := { frames := [], allocTrees := [] } }
  let tag := TbTagVal.some (.seq [.ptrTag none])
  let out := execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
    st .resultMapSome [(pathResult 32 pathLeaf, v)] [tag]
    (pathResult 40 (leafOption pathLeaf))
  (out.1, out.2.1)

private theorem map_error_valid :
    let v := Val.adtVal 1 (.tuple [.vec (danglingAligned 0) 0 0])
    mapError v = (.ok v MemoryState.empty, .some (.seq [.ptrTag none])) :=
  rfl

private theorem map_error_invalid :
    let v := Val.adtVal 1 (.tuple [.vec ⟨some 9, 0, .isize⟩ 1 1])
    mapError v = (.fault .undefined, .none) :=
  rfl

-- Exercise the vector contracts on the actual Branch layout. A page
-- token has no pointer provenance. The vector buffer does, including
-- when a push has just retired the original allocation.
private noncomputable def pathElem : MirTy :=
  match Trusted.MirSemantics.getElem? Captured.body_211.locals 1 with
  | some (.struct_ _ [.vec e, _]) => e
  | _ => .unit

-- Both body admissions call bodyIteratorUsesValidV2, including the
-- Tree Borrows check for external functions. A fresh local holds the
-- whole buffer. A caller could supply one partway through iteration.
private def frameLocalOnly (t : MirTy) : Prop :=
  let locals := [MirTy.unit, t]
  let body : Body := { argumentCount := 0, locals, basicBlocks := [] }
  bodyIteratorUsesValidV2 body = true ∧
    bodyIteratorUsesValidV2 { body with argumentCount := 1 } = false ∧
    bodyIteratorUsesValidV2 { body with locals := [t] } = false

example :
    frameLocalOnly (.struct_ ⟨4294967296, 32, 3, [0]⟩ [.vec pathElem]) ∧
    frameLocalOnly (.struct_ ⟨4294967296, 32, 3, [0, 24]⟩
      [.vec pathElem, .fnDef 17]) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

private noncomputable def branchFrame (page : UInt8) (child : Nat) :=
  Val.tuple [.bytes (List.replicate 32 (.init page none)), usizeScalarVal child]

private noncomputable def pathState (cap : Nat) : StateTb :=
  let header := encode (.vec pathElem) (.vec (ptr 5) (UInt64.ofNat cap) 1)
  let path := encode pathElem (branchFrame 74 3) ++ List.replicate (40 * (cap - 1)) .uninit
  let a : Allocation := ⟨4, 3, .mut, header, true⟩
  let b : Allocation := ⟨5, 3, .mut, path, true⟩
  let tb := miriInitAllocTree { frames := [], allocTrees := [] } 4 4 header.length
  { frames := [], nextFrameId := 2, nextTag := 6,
    tbState := miriInitAllocTree tb 5 5 path.length,
    memTags := [⟨4, vecPtrOffsetV2, 5⟩], allocRootTags := [(4, 4), (5, 5)],
    callerMem := ⟨[a]⟩, mem := { allocations := [a,b], nextAllocId := 6 } }

-- Both profiles validate the function item and its selected body before
-- advancing the path. Keeping the signature cannot mask a substitution.
private noncomputable def convert (mapper : Nat) (name : String) :=
  let ty := MirTy.struct_ ⟨4294967296, 32, 3, [0, 24]⟩ [.vec pathElem, .fnDef 17]
  let cb : Body := {
    identity := name, argumentCount := 1, locals := [pathElem, pathElem],
    basicBlocks := [] }
  pathInputV2 (pathState 1).mem cb mapper "convert" ty
    (.tuple [.vec (ptr 5) 1 1, .unit]) (.vec pathElem)

example : convert 17 "convert" = .ok (.vec (ptr 5) 1 1) := by redb_kernel_refl
example : convert 18 "convert" = .error .unsupported := by redb_kernel_refl
example : convert 17 "other" = .error .unsupported := by redb_kernel_refl

-- With no live frames the collection transfers the allocation without
-- invoking the converter. The caller must receive the same buffer tag.
private noncomputable def emptyPath (v : Val) (tag : TbTagVal) :
    Except FaultKind (List LocalSlot × List TbTagVal) :=
  let ty := MirTy.struct_ ⟨4294967296, 32, 3, [0, 24]⟩ [.vec pathElem, .fnDef 17]
  let dest := MirTy.vec pathElem
  let caller : Body := {
    argumentCount := 1, locals := [dest, ty], basicBlocks := [] }
  let cb : Body := {
    identity := "convert", argumentCount := 1, locals := [pathElem, pathElem],
    basicBlocks := [] }
  let p : Program := {
    bodies := [caller, cb], scope := .unit, pointerWidthBits := 64,
    mirProfileVersion := 3, panicStrategy := .abort,
    hasLocalPanicHandler := false }
  let f : FrameState := {
    defId := 0, blockIdx := 0, stmtIdx := 0,
    locals := [.immediate none, .immediate none] }
  let frame := FrameTb.mk 1 f [.none, .none]
  let s := pathState 1
  let st := { s with
    frames := [frame], tbState := { s.tbState with frames := [⟨1, []⟩] } }
  match startPathTb 17 "convert" {} p caller frame [] st 1 cb
      [.move ⟨1, []⟩] [(ty, .tuple [v, .unit])] [.seq [tag, .none]] ⟨0, []⟩ dest 1 with
  | .fault k => .error k
  | .step { frames := [out], .. } => .ok (out.frame.locals, out.localTags)
  | _ => .error .unsupported

example : emptyPath (.vec (ptr 5) 1 0) (.ptrTag none) = .error .undefined :=
  by redb_kernel_refl

example :
    let vec := Val.vec (ptr 5) 1 0
    emptyPath vec (.ptrTag (some 5)) =
      .ok ([.immediate (some vec), .immediate none], [.ptrTag (some 5), .none]) :=
  by dsimp only; redb_kernel_refl

example :
    let vec := Val.vec (danglingAligned 3) 0 0
    emptyPath vec (.ptrTag none) =
      .ok ([.immediate (some vec), .immediate none], [.ptrTag none, .none]) :=
  by dsimp only; redb_kernel_refl

-- Both pointers are individually valid and the first byte of either
-- allocation is UTF-8. Only the message in slot 5 overlaps the frame.
private noncomputable def expectMem : MemoryState :=
  let m := (pathState 1).mem
  { m with allocations := ⟨6, 0, .shared, bytes [65], true⟩ :: m.allocations,
           nextAllocId := 7 }

private noncomputable def expectFrame (mode : Mutability) (msg : Nat) :=
  let item := MirTy.ref mode pathElem
  execCoreCallOpWithMemOutcome expectMem (.optionExpect item)
    [(.option item, .optionVal (some (.ptr (ptr 5)))),
      (.ref .shared .str, .slicePtr (ptr msg) 1)] item

example : expectFrame .mut 5 = .fault .undefined := by redb_kernel_refl
example : expectFrame .mut 6 = .ok (.ptr (ptr 5)) expectMem := by redb_kernel_refl
example : expectFrame .shared 5 = .ok (.ptr (ptr 5)) expectMem :=
  by redb_kernel_refl

-- The compact form keeps the returned loan on Some and has no tag
-- on None. An empty slice still passes through the receiver check.
private noncomputable def firstWord (n : UInt64) : Bool :=
  let result := execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
    (pathState 1) .sliceFirstWord
    [(.ref .shared (.slice word), .slicePtr (ptr 5) n)]
    [.ptrTag (some 5)] (.option (.ref .shared word))
  match result with
  | (.ok (.optionVal none) _, .none, _) => Nat.beq n.toNat 0
  | (.ok (.optionVal (some (.ptr p))) _, .some (.ptrTag (some _)), _) =>
    Nat.beq n.toNat 1 && Nat.beq p.offsetBytes.toNat 0
  | _ => false

example : firstWord 0 = true := by redb_kernel_refl
example : firstWord 1 = true := by redb_kernel_refl

-- Exercise both terminator evaluators, including operand evaluation.
-- An accepted push must consume its source. A stale scalar opcode
-- must never provide an alternate route for copying a page lease.
private noncomputable def pushTerm (tb : Bool) (op : CoreCallOp)
    (source : Operand) : Except FaultKind (List LocalSlot) :=
  let bb : BasicBlock := {
    statements := [],
    terminator := .coreCall op [.move ⟨1, []⟩, source] ⟨0, []⟩
      (some 1) .unreachable }
  let b : Body := {
    argumentCount := 2,
    locals := [.unit, .ref .mut (.vec pathElem), pathElem],
    basicBlocks := [bb, { statements := [], terminator := .return_ }] }
  let f : FrameState := {
    defId := 0, blockIdx := 0, stmtIdx := 0,
    locals := [.immediate none, .immediate (some (.ptr (ptr 4))),
      .immediate (some (branchFrame 58 1))] }
  let s := pathState 3
  if tb then
    let p : Program := {
      bodies := [b], scope := .unit, pointerWidthBits := 64,
      mirProfileVersion := 3, panicStrategy := .abort,
      hasLocalPanicHandler := false }
    let frame := FrameTb.mk 1 f [.none, .ptrTag (some 4), .none]
    let st := { s with
      frames := [frame],
      tbState := { s.tbState with frames := [⟨1, []⟩] } }
    match evalTerminatorTb p { implicitWrites := true } b bb frame [] st
        .abort false true with
    | .fault k => .error k
    | .step { frames := [out], .. } => .ok out.frame.locals
    | _ => .error .undefined
  else
    match evalTerminatorV2 b bb f s.mem s.callerMem with
    | .fault k => .error k
    | .step { frames := [out], .. } => .ok out.locals
    | _ => .error .undefined

example : ∀ tb, pushTerm tb .vecPushPath (.move ⟨2, []⟩) =
    .ok [.immediate (some .unit), .immediate none, .immediate none] := by
  intro tb
  cases tb <;> redb_kernel_refl

example : ∀ tb, pushTerm tb .vecPushPath (.copy ⟨2, []⟩) =
    .error .unsupported := by
  intro tb
  cases tb <;> redb_kernel_refl

example : ∀ tb, pushTerm tb .vecPush (.copy ⟨2, []⟩) =
    .error .unsupported := by
  intro tb
  cases tb <;> redb_kernel_refl

private noncomputable def usePath (s : StateTb) (op : CoreCallOp)
    (mode : Mutability) (rest : List (MirTy × Val)) (dst : MirTy) :=
  execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
    s op ((.ref mode (.vec pathElem), .ptr (ptr 4)) :: rest)
    (.ptrTag (some 4) :: rest.map (fun _ => .none)) dst

private noncomputable def pushPath (cap : Nat) :=
  usePath (pathState cap) .vecPushPath .mut [(pathElem, branchFrame 58 1)] .unit

private noncomputable def pushAndRead (cap child : Nat) : Option (Val × Val) := do
  let word := MirTy.int .isize false
  let (.ok .unit _, _, s) := pushPath cap | none
  let (.ok (.scalar count) _, _, s) := usePath s .vecLen .shared [] word | none
  if count.bits.toNat != 2 then none else
  let arg := [(word, usizeScalarVal 1)]
  let (.ok (.ptr tip) _, tag, s) := usePath s .vecIndexMut .mut arg (.ref .mut pathElem)
    | none
  let .ok (_, _, s) := writePlaceTb [.ref .mut pathElem] [.immediate (some (.ptr tip))]
    [tag] s ⟨0, [.deref, .field 1 word]⟩ word (usizeScalarVal child) .none | none
  let (.ok (.ptr last) _, t, s) := usePath s .vecIndex .shared arg (.ref .shared pathElem)
    | none
  let (.ok (.slicePtr base 2) _, u, s) := usePath s .vecDeref .shared []
    (.ref .shared (.slice pathElem)) | none
  let some a := base.allocId | none
  let some b := last.allocId | none
  let .ok s := tbAccessMem s base.allocId (tbExtractPtrTag? u) base.offsetBytes.toNat 40 .read
    | none
  let .ok s := tbAccessMem s last.allocId (tbExtractPtrTag? t) last.offsetBytes.toNat 40 .read
    | none
  let .ok (some x) := loadIndirectV2 s.mem pathElem ⟨a, base.offsetBytes.toNat⟩ | none
  let .ok (some y) := loadIndirectV2 s.mem pathElem ⟨b, last.offsetBytes.toNat⟩ | none
  some (x, y)

example : pushAndRead 3 2 = some (branchFrame 74 3, branchFrame 58 2) :=
  by redb_kernel_refl

example : pushAndRead 1 0 = some (branchFrame 74 3, branchFrame 58 0) :=
  by redb_kernel_refl

private noncomputable def newPath :=
  execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
    (pathState 1) (.vecNew pathElem) [] [] (.vec pathElem)

example : (newPath.1, newPath.2.1) =
    (.ok (.vec (danglingAligned 3) 0 0) (pathState 1).mem, .ptrTag none) :=
  by redb_kernel_refl

-- A cursor takes its position and the current leaf run before
-- moving or flushing them. The old Option owns the payload tags.
-- The cleared slot must neither retain them nor return them twice.
private noncomputable def cursorOption (run : Bool) :=
  match Trusted.MirSemantics.getElem? Captured.body_192.locals 1 with
  | some (.ref _ (.struct_ _ [_, _, _, _,
      .struct_ _ [pos, _, _, _, batch, _], _, _, _])) =>
    if run then batch else pos
  | _ => MirTy.unit

private noncomputable def payload (run : Bool) : Val :=
  if run then
    let page := Val.tuple [
      .scalar ⟨.i32, false, BitVec.ofNat 128 2⟩,
      .scalar ⟨.i32, false, BitVec.ofNat 128 12⟩,
      .scalar ⟨.i8, false, BitVec.ofNat 128 0⟩]
    let direction := match Trusted.MirSemantics.getElem? Captured.body_192.locals 2 with
      | some (.enum e) => Val.enumVal e 0
      | _ => Val.unit
    .tuple [page, direction, .range 0 1,
      .tuple [.tuple [.vec (danglingAligned 3) 0 0, usizeScalarVal 0],
        .vec (ptr 5) 1 1], .scalar ⟨.i64, false, BitVec.ofNat 128 6⟩]
  else .tuple [.vec (ptr 5) 1 1, .tuple [
    .bytes (List.replicate 32 (.init 17 none)), usizeScalarVal 2, usizeScalarVal 6]]

private def payloadTag (run : Bool) : TbTagVal :=
  .some (.seq [if run then
    .seq [.seq [.none, .none, .none], .none, .none,
      .seq [.seq [.ptrTag none, .none], .ptrTag (some 5)], .none]
  else .seq [.ptrTag (some 5), .seq [.none, .none, .none]]])

private noncomputable def takeTwice (run : Bool) :
    Option (Val × TbTagVal × Val × TbTagVal × List MemPtrTag) := do
  let ty := cursorOption run
  let .adtEnum _ [_, .struct_ _ [elem]] := ty | none
  let value := Val.adtVal 1 (.tuple [payload run])
  let header := encode ty value
  let data := if run then bytes [5] else encode pathElem (branchFrame 74 3)
  let a : Allocation := ⟨4, 3, .mut, header, true⟩
  let b : Allocation := ⟨5, if run then 0 else 3, .mut, data, true⟩
  let tb := miriInitAllocTree { frames := [], allocTrees := [] } 4 4 header.length
  let start : StateTb :=
    { frames := [], nextFrameId := 2, nextTag := 6,
      tbState := miriInitAllocTree tb 5 5 data.length,
      memTags := tbRecordValTags 4 0 ty value (payloadTag run) [],
      allocRootTags := [(4, 4), (5, 5)], callerMem := ⟨[a]⟩,
      mem := { allocations := [a, b], nextAllocId := 6 } }
  let take := fun s => execCoreCallTb { implicitWrites := true } 0
    { isFreeze := true } s (.optionTake elem)
    [(.ref .mut ty, .ptr (ptr 4))] [.ptrTag (some 4)] ty
  let (.ok old _, t, next) := take start | none
  let (.ok cleared _, t', last) := take next | none
  some (old, t, cleared, t', last.memTags)

private noncomputable def takenOnce (run : Bool) :=
  some (Val.adtVal 1 (.tuple [payload run]), payloadTag run,
    Val.adtVal 0 (.tuple []), TbTagVal.some (.seq []), ([] : List MemPtrTag))

example : takeTwice false = takenOnce false := by redb_kernel_refl

example : takeTwice true = takenOnce true := by redb_kernel_refl

-- Start both native deletion methods on an empty tree. Supply the
-- little-endian bytes of 1 as a u64 or a byte slice. In the slice
-- case, the public argument is a reference to the slice reference.
namespace EmptyRemove

private def keyArg (fixed : Bool) := Val.ptr (ptr (if fixed then 10 else 11))

private noncomputable def one := encode word (usizeScalarVal 1)

private noncomputable def sliceKey :=
  encode (.ref .shared (.slice (.int .i8 false))) (.slicePtr (ptr 10) 8)

private noncomputable def releases := Val.vec (danglingAligned 2) 0 0

private def arguments (fixed : Bool) : List Val :=
  [.ptr (ptr 9), keyArg fixed]

private noncomputable def helper (fixed : Bool) : Query :=
  let b := if fixed then Captured.body_429 else Captured.body_399
  let value := Val.tuple [.ptr (ptr 4), .ptr (ptr 5), .ptr (ptr 6),
    .ptr (ptr 7), .unit, .unit, .tuple [.unit]]
  match Trusted.MirSemantics.getElem? b.locals 1 with
  | some (.ref _ (ty@(.struct_ _ (.ref _ root :: .ref _ alloc ::
      .ref _ free :: .ref _ tracker :: _)))) =>
    ⟨arguments fixed, ⟨[
      ⟨4, 4, .mut, encode root absent, true⟩,
      ⟨5, 3, .shared,
        encode alloc (.bytes (List.replicate 24 (.init 8 none))), true⟩,
      ⟨6, 3, .mut, encode free releases, true⟩,
      ⟨7, 3, .shared, encode tracker (.tuple [.ptr (ptr 8)]), true⟩,
      ⟨8, 3, .mut, one ++ one ++ List.replicate 48 (.init 1 none), true⟩,
      ⟨9, 3, .mut, encode ty value, true⟩,
      ⟨10, 3, .shared, one, true⟩,
      ⟨11, 3, .shared, sliceKey, true⟩]⟩⟩
  | _ => empty

private def missing := Val.adtVal 0 (.tuple [absent])

-- MutateHelper::delete returns Ok(None) and preserves all caller bytes.
example : invoke 429 (helper true) =
    some (.returned ⟨missing, (helper true).callerMem⟩) := by redb_kernel_refl

example : invoke 399 (helper false) =
    some (.returned ⟨missing, (helper false).callerMem⟩) := by redb_kernel_refl

-- This aggregate program includes relocation, which locks the
-- shared queue. Its handle is opaque. The separate write program
-- uses an Arc service reference for the same field.
private noncomputable def receiver (fixed : Bool) : Query :=
  let b := if fixed then Captured.body_430 else Captured.body_400
  let value := Val.tuple [.bytes (List.replicate 24 (.init 8 none)),
    .bytes (List.replicate 8 (.init 6 none)), absent,
    .bytes (List.replicate 8 (.init 7 none)),
    releases, .tuple [.ptr (ptr 8)], .unit, .unit]
  match Trusted.MirSemantics.getElem? b.locals 1 with
  | some (.ref _ ty) =>
    ⟨arguments fixed, ⟨[
      ⟨8, 3, .mut, one ++ one ++ List.replicate 48 (.init 1 none), true⟩,
      ⟨9, 4, .mut, encode ty value, true⟩,
      ⟨10, 3, .shared, one, true⟩,
      ⟨11, 3, .shared, sliceKey, true⟩]⟩⟩
  | _ => empty

-- Stop when BtreeMut::remove asks to dereference the shared queue.
-- No resolver, storage or destructor stub runs.
private noncomputable def atQueue (f : FrameState) : Bool := Id.run do
  let some b := activeFrameBody Captured.program f | return false
  let some bb := Trusted.MirSemantics.getElem? b.basicBlocks f.blockIdx
    | return false
  match bb.terminator with
  | .call 44 [.move ⟨18, []⟩] ⟨17, []⟩ (some 3) .unreachable =>
    return Nat.beq f.stmtIdx bb.statements.length
  | _ => return false

private noncomputable def untilQueue {σ : Type} (caller : σ → Option FrameState)
    (step : σ → StepResult σ TerminalOut) : Nat → σ → Option FrameState
  | 0, _ => none
  | n + 1, s =>
    let f := caller s
    if f.any atQueue then f else
      match step s with
      | .step t => untilQueue caller step n t
      | _ => none

private noncomputable def remove (fixed : Bool) :=
  let p := { Captured.program with entryDefId := if fixed then 430 else 400 }
  let q := receiver fixed
  if Nat.beq p.mirProfileVersion 2 then
    match initStateV2 p q with
    | .ok s => untilQueue
        (fun (t : State) => match t.frames with | [f] => some f | _ => none)
        (evalStepV2 p) 200 s
    | .error _ => none
  else
    match initStateTbWith p progMeta q with
    | .ok s => untilQueue
        (fun (t : StateTb) =>
          match t.frames with | [f] => some f.frame | _ => none)
        (evalStepTbWith p progMeta 0) 200 s
    | .error _ => none

private noncomputable def slots (fixed : Bool) := (remove fixed).map fun f =>
  (Trusted.MirSemantics.getElem? f.locals 12,
   Trusted.MirSemantics.getElem? f.locals 18)

-- The saved result is still Ok(None). The argument points to
-- the queue handle in the caller's own BtreeMut.
private def pending :=
  (some (LocalSlot.immediate (some missing)),
   some (LocalSlot.immediate (some (.ptr ⟨some 9, 120, .isize⟩))))

example : slots true = some pending := by redb_kernel_refl

example : slots false = some pending := by redb_kernel_refl

end EmptyRemove

end AdapterRun
