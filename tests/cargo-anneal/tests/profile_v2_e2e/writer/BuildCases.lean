-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import SequentialMir
import Captured
import Trusted.Framework.Instances
import RedbKernel
import BuildServices

namespace BuildRun
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework BuildServices

-- The two checked roots are LeafBuilder::build and BranchBuilder::build.
-- They include allocation, serialization, the cursor and builder drops,
-- and forwarding the issued handle through the success variant.
theorem sequential :
    SequentialMir.program.bodies.all (MirBodyAdmittedV2 SequentialMir.program) = true :=
  by decide +kernel

-- Tree Borrows checks admission and entry arguments. The test
-- allocator supplies a successful V2 execution below.
theorem borrowed :
    Captured.program.bodies.all (MirBodyAdmittedTb Captured.program) = true :=
  by decide +kernel

private def result := Val.adtVal 0 (.tuple [token 6])

private def size (leaf : Bool) : Nat := if leaf then 6 else 57
private noncomputable def query (b : Body) (leaf : Bool) : Query :=
  let width := Val.optionVal (some (usizeScalarVal 1))
  let one := usizeScalarVal 1
  let key := Val.slicePtr (ptr 5) 1
  let value := Val.slicePtr ⟨some 5, 1, .isize⟩ 1
  let v := Val.vec (ptr 4) 1 1
  let args := if leaf then [v, width, width, one, one] else
    [Val.vec (ptr 7) 2 2, v, one, width]
  let data := if leaf then item b 0 (.tuple [key, value])
    else item b 1 (.adtVal 0 (.tuple [key]))
  let children := if leaf then [] else [
    Allocation.mk 7 4 .mut (item b 0 (child 1) ++ item b 0 (child 2)) true]
  { args := [.tuple (args ++ [.ptr (ptr 2), .ptr (ptr 3)])]
    callerMem := ⟨[
      ⟨2, 3, .shared, blank 24, true⟩,
      ⟨3, 3, .mut, blank 48, true⟩,
      ⟨4, 3, .mut, data, true⟩,
      ⟨5, 0, .shared, [7, 8].map (fun n => AllocByte.init n none), true⟩,
      ⟨6, 0, .mut, blank (size leaf), true⟩] ++ children⟩ }

-- A successful build allocates page 6 exactly once. The only other
-- service call borrows the returned token, before any page writes.
private noncomputable def response (leaf : Bool) (b : Body) (m : MemoryState) :
    Nat → Nat → List Val → Option Val
  | 0, 3, [.ptr ⟨some 2, 0, .isize⟩, .scalar ⟨.isize, false, n⟩,
           .ptr ⟨some 3, 0, .isize⟩] =>
    if Nat.beq n.toNat (size leaf) && image m 6 (blank (size leaf))
      then some result else none
  | 1, 7, [.ptr p] =>
    match b.locals with
    | [_, .ref .mut (.opaqueHandle l)] =>
      match loadRefPointeeV2 m (.opaqueHandle l) p with
      | .ok (.bytes (.init 6 none :: rest)) =>
        if sameBytes rest (blank 47) && image m 6 (blank (size leaf)) then
          some (.slicePtr (ptr 6) (UInt64.ofNat (size leaf)))
        else none
      | _ => none
    | _ => none
  | _, _, _ => none

private noncomputable def request (issued : Nat) :=
  let m : MemoryState :=
    { nextAllocId := 7, allocations := [⟨6, 0, .mut, blank 6, true⟩] }
  response true SequentialMir.body_3 m issued 3
    [.ptr (ptr 2), usizeScalarVal 6, .ptr (ptr 3)]

example : request 0 = some result ∧ request 1 = none ∧ request 2 = none :=
  ⟨rfl, rfl, rfl⟩

private noncomputable def call (leaf : Bool) :=
  let p := entryProgForBody SequentialMir.program (if leaf then 0 else 1)
  let b := if leaf then SequentialMir.body_0 else SequentialMir.body_1
  match initStateV2 p (query b leaf) with
  | .ok s => run (response leaf) 2 p 1650 s 0
  | .error k => StepResult.fault k

private def page (leaf : Bool) : List AllocByte :=
  let word := fun (x : UInt8) n => AllocByte.init x none :: blank n
  if leaf then [1, 0, 1, 0, 7, 8].map (fun x => .init x none)
  else [2, 0, 1].map (fun x => AllocByte.init x none) ++ blank 5 ++
    word 9 15 ++ word 10 15 ++ word 1 7 ++ word 2 7 ++ [.init 7 none]

private noncomputable def finalMem (leaf : Bool) : CallerMemory :=
  let b := if leaf then SequentialMir.body_0 else SequentialMir.body_1
  ⟨(query b leaf).callerMem.allocations.map fun a =>
    match a.allocId with
    | 4 | 7 => { a with live := false }
    | 6 => { a with bytes := page leaf }
    | _ => a⟩

example : ValidEntryArgsTb Captured.body_0 (query Captured.body_0 true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb Captured.body_1 (query Captured.body_1 false) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

-- Neither service is optional, including on paths with a fixed width.
private noncomputable def missing (id : AllocId) : Query :=
  let q := query SequentialMir.body_0 true
  { q with callerMem := ⟨q.callerMem.allocations.filter fun a => !Nat.beq a.allocId id⟩ }

example : ¬ValidEntryArgsV2 SequentialMir.body_0 (missing 2) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ¬ValidEntryArgsV2 SequentialMir.body_0 (missing 3) := by
  unfold ValidEntryArgsV2
  decide +kernel

-- Exact equality also checks both input allocations are retired on
-- the branch path, as is the consumed pair buffer on the leaf path.
example : call true = .done (.returned ⟨result, finalMem true⟩) :=
  by redb_kernel_refl

example : call false = .done (.returned ⟨result, finalMem false⟩) :=
  by redb_kernel_refl
end BuildRun
