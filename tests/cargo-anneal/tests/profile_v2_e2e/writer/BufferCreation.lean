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
import RedbTb
import Trusted.MirSemantics.Boundary
import RedbKernel

namespace BufferCreation
open Trusted.MirAst Trusted.MirSemantics

private def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩

-- Both service referents keep their original size, alignment,
-- provenance and bytes, including padding. The page tracker
-- also carries its per-byte freeze information under Tree Borrows.
private def services : List Allocation :=
  [⟨1, 3, .shared, List.replicate 24 .uninit, true⟩,
   ⟨2, 3, .shared, List.replicate 48 .uninit, true⟩]

private noncomputable def key : Val := .optionVal (some (usizeScalarVal 8))

private noncomputable def query (leaf : Bool) (cap : Nat) : Query :=
  { args := [.ptr (ptr 1), .ptr (ptr 2), usizeScalarVal cap, key] ++
      if leaf then [.optionVal none] else []
    callerMem := ⟨services⟩ }

private noncomputable def expectedLeaf : TerminalOut :=
  .returned ⟨.tuple [.vec (ptr 3) 2 0, key, .optionVal none, usizeScalarVal 0,
    usizeScalarVal 0, .ptr (ptr 1), .ptr (ptr 2)],
    ⟨services ++ [⟨3, 3, .mut, List.replicate 64 .uninit, true⟩]⟩⟩

private noncomputable def expectedBranch : TerminalOut :=
  .returned ⟨.tuple [.vec (ptr 3) 3 0, .vec (ptr 4) 2 0, usizeScalarVal 0,
    key, .ptr (ptr 1), .ptr (ptr 2)],
    ⟨services ++ [⟨3, 4, .mut, List.replicate 96 .uninit, true⟩,
      ⟨4, 3, .mut, List.replicate 48 .uninit, true⟩]⟩⟩

private noncomputable def steps (prog : Program) :
    Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepV2 prog s with
    | .step t => steps prog n t
    | result => result

private noncomputable def seq (id : Nat) (q : Query) :=
  let p := entryProgForBody SequentialMir.program id
  match initStateV2 p q with
  | .ok s => steps p 180 s
  | .error k => StepResult.fault k

private noncomputable def tb (id : Nat) (q : Query) :=
  RedbTb.run id q 180

theorem admittedV2 :
    SequentialMir.program.bodies.all (BodyStaticAdmittedV2 SequentialMir.program) = true :=
  by decide +kernel

example : ValidEntryArgsV2 SequentialMir.body_0 (query true 2) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : seq 0 (query true 2) = .done expectedLeaf := by redb_kernel_refl
example : seq 1 (query false 3) = .done expectedBranch := by redb_kernel_refl
example : tb 0 (query true 2) = .done expectedLeaf := by redb_kernel_refl
example : tb 1 (query false 3) = .done expectedBranch := by redb_kernel_refl

example : seq 1 (query false 0) = .done (.aborted ⟨services⟩) :=
  by redb_kernel_refl

example : tb 1 (query false 0) = .done (.aborted ⟨services⟩) :=
  by redb_kernel_refl

namespace IntoParts

-- Compare every returned byte with the initial buffer, including
-- each vector's unused capacity and the original page-store handles.
private noncomputable def children := Val.vec (danglingAligned 4) 0 0
private noncomputable def keys := Val.vec (ptr 3) 3 2
private noncomputable def second := Val.vec (ptr 5) 3 2
private noncomputable def byteVec := MirTy.vec (.int .i8 false)

private def data := [1, 2, 3].map fun x => AllocByte.init x none
private def spare := List.replicate 24 AllocByte.uninit

-- The borrowed key is a suffix of another allocation. The second
-- key and the outer vector have unused capacity.
private noncomputable def before (source : Nat) :=
  let slice := Val.slicePtr ⟨some source, 1, .isize⟩ 2
  let first := RedbTb.encode SequentialMir.ty_8 (.adtVal 0 (.tuple [slice]))
  let owned := RedbTb.encode SequentialMir.ty_8 (.adtVal 1 (.tuple [second]))
  services ++ [⟨3, 3, .mut, first ++ owned ++ spare, true⟩,
    ⟨4, 0, .shared, data, true⟩, ⟨5, 0, .mut, data, true⟩]

private noncomputable def query (source : Nat) : Query :=
  { args := [.tuple [children, keys, usizeScalarVal 4, .optionVal none,
      .ptr (ptr 1), .ptr (ptr 2)]]
    callerMem := ⟨before source⟩ }

-- The partial move spills self into stack allocation 6. Allocation
-- 7 is the only new heap allocation visible on return.
private noncomputable def expected : TerminalOut :=
  let first := RedbTb.encode byteVec (.vec (ptr 7) 2 2)
  let owned := RedbTb.encode byteVec second
  let after := services ++ [⟨3, 3, .mut, first ++ owned ++ spare, true⟩,
    ⟨4, 0, .shared, data, true⟩, ⟨5, 0, .mut, data, true⟩,
    ⟨7, 0, .mut, data.drop 1, true⟩]
  .returned ⟨.tuple [children, keys], ⟨after⟩⟩

private noncomputable def emptyKeys := Val.vec (danglingAligned 3) 0 0
private noncomputable def empty : Query :=
  { args := [.tuple [children, emptyKeys, usizeScalarVal 0, .optionVal none,
      .ptr (ptr 1), .ptr (ptr 2)]]
    callerMem := ⟨services⟩ }

private noncomputable def emptyOut : TerminalOut :=
  .returned ⟨.tuple [children, emptyKeys], ⟨services⟩⟩

example : ValidEntryArgsV2 SequentialMir.body_2 (query 4) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : seq 2 empty = .done emptyOut := by redb_kernel_refl
example : tb 2 empty = .done emptyOut := by redb_kernel_refl
example : seq 2 (query 4) = .done expected := by redb_kernel_refl
example : tb 2 (query 4) = .done expected := by redb_kernel_refl

-- Reading an owned key's allocation through the earlier slice
-- violates disjointness before collection can write the first key.
example : ¬ ValidEntryArgsV2 SequentialMir.body_2 (query 5) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ¬ ValidEntryArgsV2 SequentialMir.body_2 (query 9) := by
  unfold ValidEntryArgsV2
  decide +kernel

end IntoParts

end BufferCreation
