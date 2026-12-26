-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditTailSpec
import LeafEraseSpec
import EraseMir

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec EraseMir
open EditTail (idle blank saved)

structure Plan where
  c : Config
  n : Nat
  limit : Nat
  row : LeafErase.Removal

abbrev Plan.i (a : Plan) := a.row.index
abbrev Plan.kw (a : Plan) := LeafErase.stride a.c.keyWidth
abbrev Plan.vw (a : Plan) := LeafErase.stride a.c.valueWidth

-- Resume after updating the surviving ends. Local 3 was the accessor,
-- and only its StorageDead remains. The four boundaries are absolute
-- offsets in the input page.
def prefixSlots (a : Plan) (last : List LocalSlot) :=
  saved .unit :: saved (.ptr LeafInput.builder) :: saved (word a.i) ::
  blank :: idle 3 (saved (word a.n) :: idle 10 (
    saved (word a.row.key.start) :: idle 3 (saved (word a.row.key.stop) ::
    idle 3 (saved (word a.row.value.start) :: idle 3 (
      saved (word a.row.value.stop) :: idle 3 (saved (word a.limit) ::
        idle 6 (saved (word a.kw) :: idle 2 (saved (word a.vw) ::
          idle 94 last))))))))

-- Overflow pairs are live before their checked operations. Leave all
-- other temporaries dead until their StorageLive.
def temp154 (rest : List LocalSlot) :=
  idle 4 (blank :: blank :: idle 5 (blank :: blank :: blank :: idle 5 (
    blank :: blank :: idle 3 (blank :: blank :: rest))))

def temp180 (rest : List LocalSlot) :=
  idle 9 (blank :: blank :: idle 32 (rest))

def temp223 (rest : List LocalSlot) :=
  idle 5 (blank :: blank :: idle 4 (blank :: blank :: blank :: idle 10 (
    blank :: blank :: rest)))

def temp249 (rest : List LocalSlot) :=
  idle 7 (blank :: .dead :: blank :: blank :: blank :: idle 32 (rest))

def temp293 (rest : List LocalSlot) :=
  idle 11 (blank :: blank :: rest)

def temp306 (rest : List LocalSlot) :=
  idle 8 (blank :: .dead :: blank :: blank :: blank :: idle 3 (blank ::
    blank :: idle 32 (rest)))

def tail (rest : List LocalSlot) :=
  temp154 (temp180 (temp223 (temp249 (temp293 (temp306 (idle 8 rest))))))

def slots (a : Plan) :=
  prefixSlots a (idle 2 (blank :: idle 12 (tail (List.replicate 12 blank))))

def tags := TbTagVal.none :: .ptrTag (some 3) ::
  List.replicate 374 TbTagVal.none

noncomputable def resume (a : Plan) (s : StateTb) :=
  { s with frames := [FrameTb.mk 1
    { defId := 0, blockIdx := 52, stmtIdx := 7, locals := slots a,
      retDst? := none, retTarget? := none } tags] }

def name :=
  "rust-path-v1::tree_store::btree_base::LeafMutator::<'b>::remove"

def Removed (a : Plan) (bs : List AllocByte) (page out : Bytes) :=
  let p := entryProgForBody program 0
  let q : Query := ⟨[.ptr LeafInput.builder, word a.i],
    EditInput.caller page bs .none⟩
  let result := EditInput.caller out bs .none
  (∃ b, Trusted.MirSemantics.getElem? program.bodies 0 = some b ∧
    b.identity = name ∧ BodyStaticAdmittedTb program b = true ∧
    ValidEntryArgsTb b q) ∧
  ∃ s t, initStateTbWith p tbProgramMeta q = .ok s ∧
    ReachesTbWith p tbProgramMeta (resume a s) t ∧
    StepTbWith p tbProgramMeta t (.done (.returned ⟨.unit, result⟩))

end RemoveTail
