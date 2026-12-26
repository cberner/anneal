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
A move into an immutable variant preserves the Arc and the caller
bytes. The offset is the start of the supplied range. Its length is
zero if the endpoints are reversed. The returned guard carries no
removal request. No other variant is inspected or constructed.
-/

namespace GuardResult
open RedbTb Captured Trusted.MirAst Trusted.MirSemantics

private noncomputable def input (reverse : Bool) : Query :=
  let page := Val.tuple [.tuple [.slicePtr (ptr 2) 8],
    .tuple [.scalar ⟨.i32, false, 5⟩, .scalar ⟨.i32, false, 17⟩, .scalar ⟨.i8, false, 0⟩]]
  let count := encode (.int .isize false) (usizeScalarVal 2)
  let weak := encode (.int .isize false) (usizeScalarVal 1)
  let data := count ++ weak ++ List.replicate 8 (.init 42 none)
  { args := [page, if reverse then .range 7 3 else .range 1 7]
    callerMem := ⟨[⟨2, 3, .mut, data, true⟩]⟩ }

private noncomputable def correct (reverse : Bool) : Val → Bool
  | .tuple [.adtVal 0 (.tuple [.tuple [.tuple [.slicePtr p n],
        .tuple [.scalar ⟨.i32, false, r⟩, .scalar ⟨.i32, false, i⟩,
          .scalar ⟨.i8, false, o⟩]]]),
      .scalar ⟨.isize, false, a⟩, .scalar ⟨.isize, false, b⟩, .adtVal 0 (.tuple []), .unit] =>
    p.allocId == some 2 && p.offsetBytes == 0 && IntWidth.beq p.width .isize &&
      n == 8 && Nat.beq r.toNat 5 && Nat.beq i.toNat 17 && Nat.beq o.toNat 0 &&
      Nat.beq a.toNat (if reverse then 7 else 1) && Nat.beq b.toNat (if reverse then 0 else 6)
  | _ => false

private noncomputable def check (id : Nat) (reverse : Bool) : Bool :=
  let q := input reverse
  match run id q 40 with
  | .done (.returned ⟨v, m⟩) =>
    correct reverse v && sameAllocations m.allocations q.callerMem.allocations
  | _ => false

example : ValidEntryArgsTb body_0 (input false) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb body_1 (input true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 0 false = true := by decide +kernel
example : check 1 false = true := by decide +kernel
example : check 1 true = true := by decide +kernel

end GuardResult
