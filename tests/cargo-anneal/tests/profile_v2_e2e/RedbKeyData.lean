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
The only mixed heap and raw-pointer body is the terminal byte copy.
Check both pinned local vectors and the final result including the
fresh allocation, byte order and absence of caller writes.
-/

namespace RedbKeyData

open RedbTb Captured Trusted.MirAst Trusted.MirSemantics

private noncomputable def entry (ty : MirTy) : Query :=
  let page := Val.tuple [.tuple [.slicePtr (ptr 2) 16], .tuple [.scalar ⟨.i32, false, 5⟩,
    .scalar ⟨.i32, false, 17⟩, .scalar ⟨.i8, false, 2⟩]]
  let record := encode ty (.tuple [page, .range 1 9, .range 9 16, .unit, .unit])
  let count := encode (.int .isize false) (usizeScalarVal 1)
  let data := ([0, 1, 255, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List UInt8).map
    (fun n => AllocByte.init n none)
  { args := [.ptr (ptr 1)]
    callerMem := ⟨[⟨1, 3, .mut, record, true⟩, ⟨2, 3, .mut, count ++ count ++ data, true⟩]⟩ }

private noncomputable def check (id : Nat) (ty : MirTy) : Bool :=
  let q := entry ty
  match run id q 65 with
  | .done (.returned ⟨.vec ⟨some a, 0, .isize⟩ 8 8, mem⟩) =>
    let data := ([1, 255, 3, 4, 5, 6, 7, 8] : List UInt8).map (fun n => AllocByte.init n none)
    let expected := q.callerMem.allocations ++ [⟨a, 0, .mut, data, true⟩]
    Nat.blt 2 a && sameAllocations mem.allocations expected
  | _ => false

example : tbArcCopyResult body_0 = true := by decide +kernel
example : tbArcCopyResult body_1 = true := by decide +kernel

example : ValidEntryArgsTb body_0 (entry ty_3) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb body_1 (entry ty_4) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 0 ty_3 = true := by decide +kernel
example : check 1 ty_4 = true := by decide +kernel

end RedbKeyData
