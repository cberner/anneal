-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditLayout
import SlotStep
import RedbKernel

namespace FinishFeed
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open WriterPage (raw token fromTable)
open EmptyEdit (ptr encode)
open SplitEdit (number target lease)
open Hit (c)

-- Invoke MutateHelper::finish_deletion with the helper's references
-- into Hit's table and a post-removal count of two. The partial
-- leaf deletes slot 1. The partial branch keeps pages 2 and 3.
private def arg := Val.tuple [.ptr (ptr 9), .ptr ⟨some 9, 88, .isize⟩,
  .ptr ⟨some 9, 64, .isize⟩, .ptr ⟨some 9, 128, .isize⟩,
  .unit, .unit, .tuple [.unit]]
private def shared := List.replicate 16 (AllocByte.init 7 none)
private noncomputable def erased :=
  Val.adtVal 2 (.tuple [.bytes shared, .adtVal 0 (.tuple [usizeScalarVal 1])])
private def repaired := Val.adtVal 3 (.tuple [.vec (ptr 15) 2 2, .vec (ptr 16) 1 1])

private def storage (bs : Bytes) :=
  bs.map fun b => AllocByte.init (UInt8.ofNat b.toNat) none
noncomputable def engine := SlotScan.run 144

noncomputable def query (leaf : Bool) : Query :=
  let ty := (WriteSeq.body_144.locals[1]?).getD .unit
  let helper := match ty with | .ref _ t => encode t arg | _ => []
  let pair := (Memory.Removal.pairType WriteSeq.program true).getD .unit
  let children := [2, 3].flatMap fun i =>
    encode pair (.tuple [number i, raw .i128 999])
  let keys := encode (.vec (.int .i8 false)) (.vec (ptr 17) 8 8)
  let extra := if leaf then [] else
    [Allocation.mk 15 4 .mut children true, ⟨16, 3, .mut, keys, true⟩,
      ⟨17, 0, .mut, storage (little 8 1), true⟩]
  let cm := Hit.input.callerMem
  ⟨[.ptr (ptr 12), if leaf then erased else repaired, raw .i64 2],
    ⟨cm.allocations ++ [⟨12, 3, .mut, helper, true⟩,
      ⟨13, 3, .mut, storage FirstInsert.spare, true⟩] ++ extra⟩⟩

-- Services 223 and 224 lend and release the original snapshot.
-- Allocation (59) returns the blank target at 13. The captured
-- builders must fill it themselves before dropping the lease.
private def ok (v : Val) := Val.adtVal 0 (.tuple [v])

private noncomputable def answer (leaf : Bool) (m : MemoryState) (id : Nat)
    (xs : List (MirTy × Val)) : Option Val := do
  let cm : CallerMemory := ⟨m.allocations⟩
  match id, argValues xs with
  | 223, [v] =>
    let (.ref .shared ty, _) ← xs.head? | none
    let .bytes h ← Memory.load cm ty v | none
    if token 16 7 h then some (.slicePtr (ptr 14) 64) else none
  | 224, [.bytes h] => if token 16 7 h then some .unit else none
  | 59, [a, .scalar ⟨.isize, false, n⟩, .ptr ⟨some 8, 16, .isize⟩] =>
    if fromTable a && Nat.beq n.toNat (if leaf then 36 else 64) &&
        decide (Memory.buffer cm (ptr 13) 64 = some FirstInsert.spare)
    then some (ok (lease 4)) else none
  | 56, [v] | 57, [v] | 64, [v] =>
    let (.ref _ ty, _) ← xs.head? | none
    let .bytes h ← Memory.load cm ty v | none
    if token 48 4 h then
      if Nat.beq id 56 then some (number 4) else some (.slicePtr (ptr 13) 64)
    else none
  | 17, [.bytes h] => if token 48 4 h then some .unit else none
  | _, _ => none

noncomputable def resume (leaf : Bool) := WriterPage.resume engine (answer leaf)

noncomputable def resolve : Memory.Pages :=
  { EmptyEdit.closed with
    shared := fun cm h => do
      if token 16 7 h then Memory.buffer cm (ptr 14) 64 else none
    writable := fun cm h => do
      if token 48 4 h then some (target 4, ← Memory.buffer cm (ptr 13) 64)
      else none }

noncomputable def observe :=
  Memory.Finish.record engine 11 c true resolve Hit.input

end FinishFeed
