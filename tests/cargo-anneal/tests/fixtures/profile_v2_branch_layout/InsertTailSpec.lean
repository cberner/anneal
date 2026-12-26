-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditTailSpec

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec EditMir
open EditTail (idle blank saved)

structure Plan where
  i : Nat
  n : Nat
  key : Bytes
  val : Bytes
  keySlot : Nat
  valSlot : Nat
  keyStart : Nat
  valStart : Nat
  keyEnd : Nat
  valEnd : Nat

-- Resume just after the second offset loop. The count, old ends and
-- starting positions have already been read. Neither accessor is needed
-- again. Leave dead the temporaries from the skipped prefix.
def prefixSlots (a : Plan) (last : List LocalSlot) :=
  saved .unit :: saved (.ptr LeafInput.builder) :: saved (word a.i) ::
  saved (LeafInput.arg 3 a.key) :: saved (LeafInput.arg 4 a.val) ::
  idle 46 (blank :: idle 3 (blank :: idle 32 (
    saved (word a.n) :: .dead :: saved (word a.keyEnd) ::
    idle 6 (saved (word a.valEnd) :: idle 6 (
      saved (word a.keyStart) :: idle 4 (saved (word a.valStart) ::
      idle 4 (saved (word a.keySlot) :: .dead :: .dead ::
        saved (word a.valSlot) :: idle 76 last)))))))

def tags : List TbTagVal :=
  .none :: .ptrTag (some 5) :: .none :: .ptrTag (some 6) ::
    .ptrTag (some 7) :: List.replicate 478 TbTagVal.none

-- Live overflow pairs are consumed before the next instruction group.
-- The other slots start dead until the corresponding StorageLive.
def temp209 (rest : List LocalSlot) :=
  idle 6 (blank :: .dead :: blank :: .dead :: .dead :: blank ::
    .dead :: .dead :: blank :: rest)

def temp224 (rest : List LocalSlot) :=
  idle 13 (blank :: idle 10 (blank :: .dead :: rest))

def temp250 (rest : List LocalSlot) :=
  idle 5 (blank :: blank :: idle 11 (blank :: idle 10 (blank ::
    .dead :: rest)))

def temp281 (rest : List LocalSlot) :=
  idle 5 (blank :: blank :: idle 3 (blank :: blank ::
    idle 4 (blank :: blank :: rest)))

def temp299 (rest : List LocalSlot) :=
  idle 44 rest

def temp343 (rest : List LocalSlot) :=
  blank :: idle 9 (blank :: idle 9 (blank :: blank ::
    rest))

def temp365 (rest : List LocalSlot) :=
  idle 5 (blank :: blank :: idle 3 (blank :: blank ::
    idle 3 (blank :: blank :: rest)))

def temp382 (rest : List LocalSlot) :=
  idle 38 (blank :: rest)

def temp421 (rest : List LocalSlot) :=
  idle 9 (blank :: idle 33 rest)

def tail (rest : List LocalSlot) :=
  temp209 (temp224 (temp250 (temp281 (temp299 (
    temp343 (temp365 (temp382 (temp421 (
    rest)))))))))

def slots (a : Plan) :=
  prefixSlots a (idle 2 (blank :: idle 12
    (tail (List.replicate 19 blank))))

noncomputable def resume (a : Plan) (s : StateTb) :=
  { s with frames := [FrameTb.mk 1
    { defId := 1, blockIdx := 81, stmtIdx := 7, locals := slots a,
      retDst? := none, retTarget? := none } tags] }

def Inserted (a : Plan) (bs : List AllocByte) (page out : Bytes) :=
  let p := entryProgForBody program 1
  let q := EditInput.insert page bs a.i a.key a.val
  let result := EditInput.caller out bs (.two a.key a.val)
  ∃ s t, initStateTbWith p tbProgramMeta q = .ok s ∧
    ReachesTbWith p tbProgramMeta (resume a s) t ∧
    StepTbWith p tbProgramMeta t (.done (.returned ⟨.unit, result⟩))

end InsertTail
