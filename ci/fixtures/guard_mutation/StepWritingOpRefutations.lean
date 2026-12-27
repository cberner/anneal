-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import PositiveSanity

/-!
# Guard Refutations for Operations That Write Through Their Receiver

`coreCallOperandsAdmittedV2` (`Trusted.MirSemantics.Step.CallsTermV2`) refuses
a destination in memory, and one that the receiver may point to.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- What `coreCallOperandsAdmittedV2` says about `op` when its moved argument
is the destination, when the destination lives in memory, and when neither is
the case. -/
noncomputable def writingOpOperandsV2 (op : CoreCallOp) : Bool × Bool × Bool :=
  let dst : Place := ⟨0, []⟩
  (coreCallOperandsAdmittedV2 [.immediate none] op [.move dst] dst,
    coreCallOperandsAdmittedV2 [.indirect ⟨1, 0⟩] op [.copy ⟨1, []⟩] dst,
    coreCallOperandsAdmittedV2 [.immediate none] op [.move ⟨1, []⟩] dst)

/-- Guard `core_writing_vec_op_dst`: `core::mem::take`, `Vec::pop`,
`Vec::remove`, and `Vec::swap_remove`, which write through their receiver,
refuse an aliased or in-memory destination local. -/
theorem refute_core_writing_vec_op_dst :
    writingOpOperandsV2 (.vec (.memTake u8Ty)) = (false, false, true) ∧
      writingOpOperandsV2 (.vec .pop) = (false, false, true) ∧
      writingOpOperandsV2 (.vec .remove) = (false, false, true) ∧
      writingOpOperandsV2 (.vec .swapRemove) = (false, false, true) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `core_writing_btree_set_op_dst`: `BTreeSet::insert`, which writes
through its receiver, refuses an aliased or in-memory destination local. -/
theorem refute_core_writing_btree_set_op_dst :
    writingOpOperandsV2 (.btreeSet (.insert u8Ty)) = (false, false, true) :=
  rfl

end GuardMutation
