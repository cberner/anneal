-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ServiceRun

namespace SequentialQueries
open Trusted.MirAst Trusted.MirSemantics ServiceRun Captured

private noncomputable def builder (id : Nat) : Query :=
  let parent := encode ty_12 (.tuple [.vec (danglingAligned 4) 0 0,
    .vec (ptr 4) 3 3, usizeScalarVal 8, .optionVal none, .ptr (ptr id), .tuple []])
  let first := encode ty_8 (.adtVal 0 (.tuple [.slicePtr (ptr 5) 2]))
  let second := encode ty_8 (.adtVal 1 (.tuple [.vec (ptr 6) 3 3]))
  let last := encode ty_8 (.adtVal 0 (.tuple [.slicePtr (ptr 5) 3]))
  let values := [1, 2, 3].map fun b => AllocByte.init b none
  { args := [.ptr (ptr 1)]
    callerMem := ⟨[⟨1, 3, .shared, parent, true⟩,
      ⟨4, 3, .mut, first ++ second ++ last, true⟩,
      ⟨5, 0, .shared, values, true⟩, ⟨6, 0, .mut, values, true⟩, service]⟩ }

private def variablePage : List UInt8 :=
  [1, 0, 3, 0, 29, 0, 0, 0, 31, 0, 0, 0, 34, 0, 0, 0,
    35, 0, 0, 0, 39, 0, 0, 0, 40, 0, 0, 0,
    1, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 6]

private noncomputable def plan (fixed : Bool) (indexes : List Nat) : Query :=
  let parent := encode (if fixed then ty_30 else ty_21) (.tuple [
    .tuple [], .ptr (ptr 7), .tuple [], .tuple [], .tuple [], .tuple [], .tuple []])
  let page := if fixed then [1, 0, 2, 0] ++ List.replicate 32 0 else variablePage
  let width := Val.optionVal (if fixed then some (usizeScalarVal 8) else none)
  let view := encode ty_22 (.tuple [.slicePtr (ptr 2) (UInt64.ofNat page.length),
    width, width, usizeScalarVal (if fixed then 2 else 3)])
  let slots := indexes.flatMap fun i =>
    encode (.int .isize false) (usizeScalarVal i)
  { args := [.ptr (ptr 4), .ptr (ptr 1),
      .slicePtr (ptr 3) (UInt64.ofNat indexes.length)]
    callerMem := ⟨[⟨1, 3, .shared, view, true⟩,
      ⟨2, 0, .shared, page.map (fun b => .init b none), true⟩,
      ⟨3, 3, .shared, slots, true⟩, ⟨4, 3, .shared, parent, true⟩, service]⟩ }

private noncomputable def disposition (n i : Nat) :=
  Val.tuple [usizeScalarVal n,
    .enumVal ⟨1713722902, .isize, true, .scalar .i8 false, [0, 1, 2]⟩ i]

theorem admitted : program.bodies.all (MirBodyAdmittedV2 program) = true :=
  by decide +kernel

example : ValidEntryArgsV2 body_2 (builder 7) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ¬ValidEntryArgsV2 body_2 (builder 99) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ValidEntryArgsV2 body_3 (plan false [0, 2]) := by
  unfold ValidEntryArgsV2
  decide +kernel

-- Three keys occupy 124 bytes. One byte less forces a split.
example : call 2 (builder 7) 124 = result (builder 7) (.bool false) :=
  by redb_kernel_refl

example : call 2 (builder 7) 123 = result (builder 7) (.bool true) :=
  by redb_kernel_refl

-- Six payload bytes and twelve header/offset bytes remain. Equality
-- with floor(page size / 3) requires a rebuild. Strictly less merges.
example : call 3 (plan false [0, 2]) 54 =
    result (plan false [0, 2]) (disposition 1 2) := by redb_kernel_refl

example : call 3 (plan false [0, 2]) 57 =
    result (plan false [0, 2]) (disposition 1 1) := by redb_kernel_refl

example : call 4 (plan true [0]) 60 =
    result (plan true [0]) (disposition 1 2) := by redb_kernel_refl

example : call 4 (plan true [0, 1]) 64 =
    result (plan true [0, 1]) (disposition 0 0) := by redb_kernel_refl

end SequentialQueries
