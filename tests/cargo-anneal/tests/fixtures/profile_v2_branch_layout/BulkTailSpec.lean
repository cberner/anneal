-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemoveTailSpec

namespace BulkTail
open Trusted.MirAst Trusted.MirSemantics Spec EraseMir
open EditTail (idle blank saved)

structure Plan where
  n : Nat
  removed : Nat

-- The loops have finished. Of the range descriptor and its derived
-- lengths, only the new count (local 85) is read again. Keep the other
-- live locals as uninitialized slots until their StorageDead.
def prefixSlots (a : Plan) (last : List LocalSlot) :=
  saved .unit :: saved (.ptr LeafInput.builder) :: blank :: blank ::
    idle 75 (blank :: idle 2 (blank :: idle 2 (
      saved (word (a.n - a.removed)) :: idle 4 (blank :: idle 12 (
        blank :: blank :: idle 145 last)))))

def slots (a : Plan) :=
  prefixSlots a (idle 12 (List.replicate 16 blank))

def tags := TbTagVal.none :: .ptrTag (some 3) ::
  List.replicate 276 TbTagVal.none

noncomputable def resume (a : Plan) (s : StateTb) :=
  { s with frames := [FrameTb.mk 1
    { defId := 13, blockIdx := 98, stmtIdx := 2, locals := slots a,
      retDst? := none, retTarget? := none } tags] }

-- Reuse the single-removal entry to create a fresh receiver and its
-- retagged page. Resume remove_index_ranges on that heap immediately
-- before its last write. The range slices are no longer observed here.
def Written (a : Plan) (bs : List AllocByte) (page out : Bytes) :=
  let p := entryProgForBody program 13
  let q : Query := ⟨[.ptr LeafInput.builder, word 0],
    EditInput.caller page bs .none⟩
  let result := EditInput.caller out bs .none
  (∃ b, Trusted.MirSemantics.getElem? program.bodies 13 = some b ∧
    b.identity =
      "rust-path-v1::tree_store::btree_base::LeafMutator::<'b>::remove_index_ranges" ∧
    BodyStaticAdmittedTb program b = true) ∧
  ∃ s t, initStateTbWith (entryProgForBody program 0) tbProgramMeta q = .ok s ∧
    ReachesTbWith p tbProgramMeta (resume a s) t ∧
    StepTbWith p tbProgramMeta t (.done (.returned ⟨.unit, result⟩))

end BulkTail
