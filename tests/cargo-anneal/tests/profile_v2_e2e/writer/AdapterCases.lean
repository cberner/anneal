-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RedbKernel
import Init.NotationExtra
import MutatorTypes
import Trusted.Framework.Instances

namespace AdapterRun
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

private def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩
private def bytes (ns : List UInt8) := ns.map fun n => AllocByte.init n none
private noncomputable def encode (ty : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | _ => []

private noncomputable def header (b : Body) (i : Nat) (v : Val) :=
  match Trusted.MirSemantics.getElem? b.locals i with
  | some (.ref _ ty) => encode ty v
  | _ => []

private def atOffset (id : Nat) (off : UInt64) : PtrVal := ⟨some id, off, .isize⟩

-- The logical first item starts in slot three. The second wraps to
-- slot zero. The two unused slots have no initialized bytes.
private noncomputable def query (b : Body) (off : UInt64) : Query :=
  let ring := Val.tuple [.vec (ptr 5) 4 3, usizeScalarVal 2]
  let buffer := Val.tuple [ring, .vec (ptr 6) 4 4]
  let pair := fun i => [i, i + 1, i + 1, i + 2].flatMap fun n =>
    encode (.int .isize false) (usizeScalarVal n)
  let view := match Trusted.MirSemantics.getElem? b.locals 1 with
    | some (.ref _ (.struct_ _ [.ref _ t])) => encode t buffer
    | _ => []
  { args := [.ptr (ptr 7), .ptr (atOffset 5 off)]
    callerMem := ⟨[
      ⟨4, 3, .shared, view, true⟩,
      ⟨5, 3, .mut, pair 2 ++ List.replicate 64 .uninit ++ pair 0, true⟩,
      ⟨6, 0, .mut, bytes [4, 7, 6, 9], true⟩,
      ⟨7, 3, .mut, header b 1 (.tuple [.ptr (ptr 4)]), true⟩]⟩ }

private def expected (i : UInt64) := Val.tuple [
  .slicePtr (atOffset 6 i) 1, .slicePtr (atOffset 6 (i + 1)) 1]

private noncomputable def run (p : Program) : Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepV2 p s with
    | .step t => run p n t
    | other => other

private noncomputable def runTb (p : Program) : Nat → StateTb → StepResult StateTb TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepTbWith p progMeta 0 s with
    | .step t => runTb p n t
    | other => other

private def result {σ : Type} : StepResult σ TerminalOut → Option TerminalOut
  | .done out => some out
  | _ => none

private noncomputable def invoke (id : Nat) (q : Query) :=
  let p := { Captured.program with entryDefId := id }
  if Nat.beq p.mirProfileVersion 2 then
    match initStateV2 p q with
    | .ok s => result (run p 100 s)
    | .error _ => none
  else
    match initStateTbWith p progMeta q with
    | .ok s => result (runTb p 100 s)
    | .error _ => none

-- Apply the actual closure from OwnedEntryBuffer::entries to each
-- range pair. Check both the exact references and the returned heap.
private noncomputable def call (off : UInt64) :=
  invoke 91 (query Captured.body_91 off)

example : call 96 =
    some (.returned ⟨expected 0, (query Captured.body_91 96).callerMem⟩) :=
  by redb_kernel_refl

example : call 0 =
    some (.returned ⟨expected 2, (query Captured.body_91 0).callerMem⟩) :=
  by redb_kernel_refl

private def empty := Val.ptr ⟨none, 1, .isize⟩
private def page := Val.tuple [
  .scalar ⟨.i32, false, BitVec.ofNat 128 3⟩,
  .scalar ⟨.i32, false, BitVec.ofNat 128 12⟩,
  .scalar ⟨.i8, false, BitVec.ofNat 128 0⟩]
private def checksum := Val.scalar ⟨.i128, false, BitVec.ofNat 128 999⟩
private def upper := Val.vec (ptr 6) 2 2
private def child := Val.tuple [page, upper]
private noncomputable def elem : MirTy :=
  match Trusted.MirSemantics.getElem? Captured.body_125.locals 2 with
  | some (.ref _ t) => t
  | _ => .unit
private noncomputable def inserted : Query :=
  { args := [empty, .ptr (ptr 8)]
    callerMem := ⟨[
      ⟨6, 0, .mut, bytes [4, 7], true⟩,
      ⟨8, 3, .shared, encode elem child, true⟩]⟩ }
private noncomputable def consumed : Query :=
  { args := [empty, child]
    callerMem := ⟨[⟨6, 0, .mut, bytes [4, 7], true⟩]⟩ }

-- replace_leaf_children borrows a key and splice_insert_run moves
-- one. Both callbacks install the deferred checksum. Tree Borrows
-- uses the enum layout for Option<&[u8]>.
private noncomputable def someKey :=
  if Nat.beq Captured.program.mirProfileVersion 2 then
    Val.optionVal (some (.slicePtr (ptr 6) 2))
  else Val.adtVal 1 (.tuple [.slicePtr (ptr 6) 2])

example : invoke 125 inserted =
    some (.returned ⟨.tuple [page, checksum, someKey], inserted.callerMem⟩) :=
  by redb_kernel_refl

example : invoke 127 consumed =
    some (.returned ⟨.tuple [page, checksum, .optionVal (some upper)], consumed.callerMem⟩) :=
  by redb_kernel_refl

private noncomputable def mem := entryMemoryWithCaller inserted.callerMem

private noncomputable def ty (i : Nat) : MirTy :=
  match Trusted.MirSemantics.getElem? Captured.body_196.locals i with
  | some t => t
  | _ => .unit

-- The mapper for the two ranges and the mapper for inserted pages
-- return the same type. Their inputs prevent interchanging them.
example : childMappersV2 (ty 136) (ty 160) Captured.body_153 Captured.body_125 =
    some (elem, empty) := by redb_kernel_refl

example : childMappersV2 (ty 136) (ty 160) Captured.body_125 Captured.body_153 =
    none := by redb_kernel_refl

-- Exercise each transition including the byte offset of the field
-- advanced under the iterator's unique borrow. Use two distinct
-- environments of the same type so selecting the wrong one fails.
private def chain (i j : UInt64) (s : Val) :=
  Val.tuple [.range i 1, .ptr (ptr 4), s, .tuple [], .range j 4, .ptr (ptr 9)]

private def src := Val.slicePtr (ptr 8) 1
private def tail := Val.slicePtr (atOffset 8 40) 0

example : childChainNextV2 mem elem (chain 0 3 src) =
    .ok (some (0, .ptr (ptr 4), usizeScalarVal 0, chain 1 3 src)) :=
  by redb_kernel_refl

example : childChainNextV2 mem elem (chain 1 3 src) =
    .ok (some (24, .tuple [], .ptr (ptr 8), chain 1 3 tail)) :=
  by redb_kernel_refl

example : childChainNextV2 mem elem (chain 1 3 tail) =
    .ok (some (40, .ptr (ptr 9), usizeScalarVal 3, chain 1 4 tail)) :=
  by redb_kernel_refl

example : childChainNextV2 mem elem (chain 1 4 tail) =
    .ok none := by redb_kernel_refl

example : collectArgV2 mem (.tuple [.vec (ptr 8) 1 1, .tuple []]) 0 elem =
    .ok child := by redb_kernel_refl

private def entries := Val.tuple [
  .slicePtr (atOffset 5 96) 1, .slicePtr (ptr 5) 1, .tuple [.ptr (ptr 4)]]
private noncomputable def wrapped := entryMemoryWithCaller (query Captured.body_91 96).callerMem

example : collectItemV2 wrapped entries 0 =
    .ok (.ptr (atOffset 5 96), false) := by redb_kernel_refl
example : collectItemV2 wrapped entries 1 =
    .ok (.ptr (ptr 5), true) := by redb_kernel_refl
example : collectItemV2 wrapped entries 2 =
    .error .undefined := by redb_kernel_refl

-- build_replacement_leaves borrows its optional range in block 51.
-- Read the actual move in block 64 after promotion to the stack.
-- Inspect the stored discriminant and both bounds after the move.
-- The promoted range carries no pointer tags in either profile.
private noncomputable def takeRange (v : Val) :
    Except FaultKind (Option Val × Except FaultKind (Option Val) ×
      TbTagVal × List MemPtrTag) :=
  let b := Captured.body_176
  match Trusted.MirSemantics.getElem? b.basicBlocks 64 with
  | some block =>
    match Trusted.MirSemantics.getElem? block.statements 1 with
    | some (.assign ⟨127, []⟩ (.use (.move src))) =>
      let slots := List.replicate 21 LocalSlot.dead ++ [.immediate (some v)]
      if Nat.beq Captured.program.mirProfileVersion 2 then
        match promoteLocalToMemory b.locals slots MemoryState.empty 21 with
        | .error k => .error k
        | .ok (t, mp, ls, m) =>
          (readPlaceV2 b.locals ls m true src).map fun (_, value, _, mem) =>
            (value, loadIndirectV2 mem t mp, .none, [])
      else
        let st : StateTb :=
          { frames := [], nextFrameId := 1, nextTag := 1
            tbState := { frames := [], allocTrees := [] }
            memTags := [], allocRootTags := [], mem := MemoryState.empty }
        let tags := List.replicate 22 TbTagVal.none
        match promoteLocalToMemoryTb b.locals slots tags st 21 with
        | .error k => .error k
        | .ok (t, mp, ls, ts, s) =>
          (readPlaceTb b.locals ls ts s true src).map fun (_, value, tv, _, _, out) =>
            (value, loadIndirectV2 out.mem t mp, tv, out.memTags)
    | _ => .error .unsupported
  | _ => .error .unsupported

example : takeRange (.adtVal 1 (.tuple [.range 3 8])) =
    .ok (some (.range 3 8), .ok (some (.adtVal 1 (.tuple [.range 3 8]))), .none, []) :=
  by redb_kernel_refl

-- MIR downcasts select a layout. A tag mismatch on its own cannot
-- establish undefined behavior (loadVariantV2).
example : takeRange (.adtVal 0 (.tuple [])) =
    .error .unsupported := by redb_kernel_refl

end AdapterRun
