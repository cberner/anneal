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
Execute Btree::len for both key types. The receiver view keeps the
128-byte layout, including the storage of the three unread handle
fields. Only the header and hint have visible data in this view.
-/

namespace RedbLength

open RedbTb Captured Trusted.MirAst Trusted.MirSemantics

private def scalar (w : IntWidth) (n : Nat) : Val := .scalar ⟨w, false, BitVec.ofNat 128 n⟩

private def root : Option Nat → Val
  | none => .adtVal 0 (.tuple [])
  | some n =>
    let page := Val.tuple [scalar .i32 5, scalar .i32 7, scalar .i8 2]
    let header := Val.tuple [page, scalar .i128 37, scalar .i64 n]
    .adtVal 1 (.tuple [header])

private noncomputable def tree (ty : MirTy) (len : Option Nat) : Query :=
  let hint := match ty_21 with
    | .enum e => Val.enumVal e 0
    | _ => Val.unit
  let bytes := encode ty (.tuple [.tuple [], .tuple [], .tuple [], root len, hint, .unit, .unit])
  { args := [.ptr (ptr 1)], callerMem := ⟨[⟨1, 4, .mut, bytes, true⟩]⟩ }

private noncomputable def returns (id : Nat) (q : Query) (expected : Nat) : Bool :=
  match run id q 24 with
  | .done (.returned ⟨.adtVal 0 (.tuple [.scalar ⟨.i64, false, bits⟩]), mem⟩) =>
    Nat.beq bits.toNat expected && sameAllocations mem.allocations q.callerMem.allocations
  | _ => false

-- A nonempty header with a high bit set exercises the full u64 result.
example : ValidEntryArgsTb body_0 (tree ty_22 (some 9223372036854775825)) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb body_1 (tree ty_27 none) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

-- Both instantiations dispatch to their own closure on Some. With no
-- root they return the eager default.
example : returns 0 (tree ty_22 none) 0 = true := by decide +kernel
example : returns 0 (tree ty_22 (some 9223372036854775825)) 9223372036854775825 = true :=
  by decide +kernel
example : returns 1 (tree ty_27 none) 0 = true := by decide +kernel
example : returns 1 (tree ty_27 (some 43)) 43 = true := by decide +kernel

end RedbLength
