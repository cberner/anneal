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
Execute Cursor::check_not_errored. The cursor view keeps all 96 bytes,
including the unread path, leaf and manager storage. Each instantiation
must return Ok(()) when clear and Err(StorageError::PreviousIo) when
latched. The full caller memory is compared on both paths.
-/

namespace RedbStatus

open RedbTb Captured Trusted.MirAst Trusted.MirSemantics

private noncomputable def cursor (ty : MirTy) (errored : Bool) : Query :=
  let page := Val.tuple [.scalar ⟨.i32, false, 5⟩, .scalar ⟨.i32, false, 7⟩,
    .scalar ⟨.i8, false, 2⟩]
  let hint := match ty_16 with
    | .enum e => Val.enumVal e 1
    | _ => Val.unit
  let bytes := encode ty (.tuple [page, .tuple [], .tuple [], .tuple [], hint,
    .bool errored, .unit, .unit])
  { args := [.ptr (ptr 1)], callerMem := ⟨[⟨1, 3, .mut, bytes, true⟩]⟩ }

private noncomputable def status (id : Nat) (q : Query) (errored : Bool) : Bool :=
  match run id q 24, errored with
  | .done (.returned ⟨.adtVal 0 (.tuple [.unit]), mem⟩), false
  | .done (.returned ⟨.adtVal 1 (.tuple [.adtVal 4 (.tuple [])]), mem⟩), true =>
    sameAllocations mem.allocations q.callerMem.allocations
  | _, _ => false

example : ValidEntryArgsTb body_0 (cursor ty_17 false) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb body_1 (cursor ty_21 true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : status 0 (cursor ty_17 false) false = true := by decide +kernel
example : status 0 (cursor ty_17 true) true = true := by decide +kernel
example : status 1 (cursor ty_21 false) false = true := by decide +kernel
example : status 1 (cursor ty_21 true) true = true := by decide +kernel

end RedbStatus
