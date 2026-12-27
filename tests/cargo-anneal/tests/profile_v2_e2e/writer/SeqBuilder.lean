-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import SizeMir
import Captured
import Trusted.MirSemantics.Boundary
import RedbKernel
import PackingPlan

namespace SequentialBuilder
open Trusted.MirAst Trusted.MirSemantics

private noncomputable def run (p : Program) :
    Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | i + 1, s =>
    match evalStepV2 p s with
    | .step t => run p i t
    | result => result

private noncomputable def call (p : Program) (q : Query) (n : Nat) :
    StepResult State TerminalOut :=
  match initStateV2 p q with
  | .ok s => run p n s
  | .error k => .fault k

private noncomputable def width (w : Option Nat) :=
  Val.optionVal (w.map usizeScalarVal)

-- LeafBuilder::required_bytes copies the widths out of a shared
-- builder. The unread fields here hold uninitialized bytes. A read
-- through the allocator or tracker would have no valid pointer.
namespace Sizing
open SizeMir

private noncomputable def query (k v : Option Nat) (n total : Nat) : Query :=
  let fields := [Val.tuple [], width k, width v, usizeScalarVal 0,
    usizeScalarVal 0, Val.tuple [], Val.tuple []]
  let owner := match encodeValV2 profileV2TargetEndian ty_3 (.tuple fields) with
    | .ok bs => bs
    | .error _ => []
  ⟨[.ptr ⟨some 1, 0, .isize⟩, usizeScalarVal n, usizeScalarVal total],
    ⟨[⟨1, 3, .shared, owner, true⟩]⟩⟩

private noncomputable def size (q : Query) (n : Nat) :=
  call program q 200 = .done (.returned ⟨usizeScalarVal n, q.callerMem⟩)

theorem admitted : program.bodies.all (BodyStaticAdmittedV2 program) = true :=
  by decide +kernel

example : ValidEntryArgsV2 body_0 (query none none 2 7) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : size (query none none 2 7) 27 := by
  unfold size
  redb_kernel_refl

example : size (query (some 8) (some 8) 2 32) 36 := by
  unfold size
  redb_kernel_refl

example : size (query (some 2) none 2 7) 19 := by
  unfold size
  redb_kernel_refl

-- The final addition must not wrap.
example : call program (query none none 1 18446744073709551615) 200 =
    .done (.aborted (query none none 1 18446744073709551615).callerMem) :=
  by redb_kernel_refl

end Sizing

-- Reconstruct the entire branch owner after borrowing its child vector.
-- The bytes at 40..80 cover the key vector and both service slots.
-- Fill those slots with arbitrary data and require byte-for-byte stability.
namespace Children
open SizeMir

private def uint (w : IntWidth) (n : Nat) : Val :=
  .scalar ⟨w, false, BitVec.ofNat 128 n⟩

private def page (i : Nat) : Val :=
  .tuple [uint .i32 5, uint .i32 i, uint .i8 1]

private def checksum (i : Nat) := uint .i128 (2^96 + i)
private def child (i : Nat) : Val := .tuple [page i, checksum i]

private noncomputable def encode (ty : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | .error _ => []

private noncomputable def memory (x : UInt8) (ids : List Nat) : CallerMemory :=
  let raw := encode ty_9 (.tuple [.vec ⟨some 2, 0, .isize⟩ 2 (UInt64.ofNat ids.length),
    .tuple [], usizeScalarVal 0, .optionVal none, .tuple [], .tuple []])
  let owner := raw.take 40 ++ List.replicate 40 (.init x none) ++ raw.drop 80
  let data := ids.flatMap fun i => encode ty_5 (child i)
  let children := data ++ List.replicate (64 - data.length) .uninit
  ⟨[⟨1, 3, .mut, owner, true⟩, ⟨2, 4, .mut, children, true⟩]⟩

private noncomputable def query (x : UInt8) (ids : List Nat)
    (args : List Val) : Query :=
  ⟨.ptr ⟨some 1, 0, .isize⟩ :: args, memory x ids⟩

private noncomputable def changeAt (x : UInt8) (i : Nat) :=
  query x [7] [usizeScalarVal i, page 9, checksum 9]

private noncomputable def push (x : UInt8) := query x [7] [page 9, checksum 9]

private noncomputable def runAt (i : Nat) (q : Query) :=
  call (entryProgForBody program i) q 200

example : ValidEntryArgsV2 body_1 (changeAt 13 0) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ValidEntryArgsV2 body_2 (push 0) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ValidEntryArgsV2 body_3 (query 19 [7] []) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ∀ x, runAt 1 (changeAt x 0) =
    .done (.returned ⟨.unit, memory x [9]⟩) := by redb_kernel_refl

example : ∀ x, runAt 1 (changeAt x 1) =
    .done (.aborted (memory x [7])) := by redb_kernel_refl

example : ∀ x, runAt 2 (push x) =
    .done (.returned ⟨.unit, memory x [7, 9]⟩) := by redb_kernel_refl

example : ∀ x, runAt 3 (query x [7] []) =
    .done (.returned ⟨.adtVal 1 (.tuple [child 7]), memory x [7]⟩) :=
  by redb_kernel_refl

example : ∀ x, runAt 3 (query x [7, 9] []) =
    .done (.returned ⟨.adtVal 0 (.tuple []), memory x [7, 9]⟩) :=
  by redb_kernel_refl

example : ∀ x, runAt 3 (query x [] []) =
    .done (.aborted (memory x [])) := by redb_kernel_refl

end Children

namespace Packing
open Captured PackingPlan

private noncomputable def plan (q : Query) : Option (List Val) :=
  match call program q 1200 with
  | .done (.returned ⟨.vec p cap len, cm⟩) => ranges p cap len cm
  | _ => none

theorem admitted : program.bodies.all (BodyStaticAdmittedV2 program) = true :=
  by decide +kernel

example : ValidEntryArgsV2 body_0 (query 2 4 none none 25) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : plan (query 2 2 none none 25) = some [] := by redb_kernel_refl
example : plan (query 2 4 none none 25) = some [.range 0 2] :=
  by redb_kernel_refl
example : plan (query 2 4 none none 24) = some [.range 0 1, .range 1 2] :=
  by redb_kernel_refl
example : plan (query 2 5 none none 25) = some [.range 0 2, .range 2 3] :=
  by redb_kernel_refl
example : plan (query 2 5 (some 1) none 25) = some [.range 0 3] :=
  by redb_kernel_refl
example : plan (query 31 32 none none 25) = some [.range 0 1] :=
  by redb_kernel_refl

end Packing

end SequentialBuilder
