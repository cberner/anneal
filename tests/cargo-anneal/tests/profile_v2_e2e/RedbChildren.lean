-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Captured
import Trusted.MirSemantics.Boundary
import RedbTb

/-!
Exercise all three BranchBuilder child paths on the pinned layouts.
Reconstruct the expected 88-byte owner and its 32-byte records separately.
When the two slots fill, check that the next push moves the records to
a fresh four-slot buffer and retires the old one.
-/

namespace RedbChildren

open RedbTb Captured Trusted.MirAst Trusted.MirSemantics

private def uint (w : IntWidth) (n : Nat) : Val :=
  .scalar ⟨w, false, BitVec.ofNat 128 n⟩

private def page (i : Nat) : Val :=
  .tuple [uint .i32 5, uint .i32 i, uint .i8 1]

private def checksum (i : Nat) := uint .i128 (2^96 + i)
private def child (i : Nat) : Val := .tuple [page i, checksum i]

private noncomputable def children (id cap : Nat) (ids : List Nat) : Allocation :=
  let data := ids.flatMap fun i => encode ty_1 (child i)
  ⟨id, 4, .mut, data ++ List.replicate (32 * cap - data.length) .uninit, true⟩

private def service (id size : Nat) : Allocation :=
  ⟨id, 3, .mut, List.replicate size .uninit, true⟩

private noncomputable def owner (t : MirTy) (id : Nat) (cap len : UInt64) : Allocation :=
  let data := encode t (.tuple [.vec (ptr id) cap len,
    .vec (danglingAligned 3) 0 0, usizeScalarVal 0, .optionVal none,
    .ptr (ptr 2), .ptr (ptr 3)])
  ⟨1, 3, .mut, data, true⟩

private noncomputable def query (t : MirTy) (ids : List Nat) (args : List Val) : Query :=
  { args := .ptr (ptr 1) :: args
    callerMem := ⟨[owner t 4 2 (UInt64.ofNat ids.length), service 2 24, service 3 48,
      children 4 2 ids]⟩ }

private noncomputable def replace (i : Nat) : Query :=
  query ty_7 [7] [usizeScalarVal i, page 9, checksum 9]

private noncomputable def push (ids : List Nat) : Query :=
  query ty_7 ids [page 9, checksum 9]

private noncomputable def inspect (ids : List Nat) : Query := query ty_11 ids []

private noncomputable def changed (id : Nat) (q : Query) (ids : List Nat) : Bool :=
  match run id q 100 with
  | .done (.returned ⟨.unit, mem⟩) =>
    sameAllocations mem.allocations (query ty_7 ids []).callerMem.allocations
  | _ => false

private noncomputable def aborts (id : Nat) (q : Query) : Bool :=
  match run id q 100 with
  | .done (.aborted mem) => sameAllocations mem.allocations q.callerMem.allocations
  | _ => false

private noncomputable def readChild (ids : List Nat) (expected : Val) : Bool :=
  let q := inspect ids
  match run 2 q 100 with
  | .done (.returned ⟨v, mem⟩) =>
    same ⟨0, 4, .mut, encode ty_10 v, true⟩ ⟨0, 4, .mut, encode ty_10 expected, true⟩ &&
      sameAllocations mem.allocations q.callerMem.allocations
  | _ => false

private noncomputable def grows : Bool :=
  match run 1 (push [7, 8]) 100 with
  | .done (.returned ⟨.unit, mem⟩) =>
    sameAllocations mem.allocations [owner ty_7 5 4 3, service 2 24, service 3 48,
      { children 4 2 [7, 8] with live := false }, children 5 4 [7, 8, 9]]
  | _ => false

example : ValidEntryArgsTb body_0 (replace 0) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb body_1 (push [7]) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb body_2 (inspect [7]) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : changed 0 (replace 0) [9] = true := by decide +kernel
example : aborts 0 (replace 1) = true := by decide +kernel
example : changed 1 (push [7]) [7, 9] = true := by decide +kernel
example : grows = true := by decide +kernel

example : readChild [7] (.adtVal 1 (.tuple [child 7])) = true := by decide +kernel
example : readChild [7, 9] (.adtVal 0 (.tuple [])) = true := by decide +kernel
example : aborts 2 (inspect []) = true := by decide +kernel

end RedbChildren
