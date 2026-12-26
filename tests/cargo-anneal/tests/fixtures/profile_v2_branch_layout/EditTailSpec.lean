-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditExecSpec

namespace EditTail
open Trusted.MirAst Trusted.MirSemantics Spec EditMir

-- Re-enter the captured replacement body after the last offset update.
-- The helper calls above this point run independently. Restore the live
-- scalar inputs of the suffix on a fresh receiver over the shifted page.
-- No accessor or range iterator remains to be read.
structure Plan where
  index : Nat
  n : Nat
  start : Nat
  stop : Nat
  old : Nat
  data : Bytes

def saved (v : Val) := LocalSlot.immediate (some v)
def blank := LocalSlot.immediate none

-- Skip locals that are never read or written again.
def idle : Nat → List LocalSlot → List LocalSlot
  | 0, rest => rest
  | n + 1, rest => .dead :: idle n rest

noncomputable def prefixSlots (a : Plan) (last : List LocalSlot) :=
  saved .unit :: saved (.ptr LeafInput.builder) :: saved (word a.index) ::
  saved (LeafInput.arg 3 a.data) :: idle 23 (
  blank :: .dead :: .dead :: .dead :: saved (word a.n) :: .dead ::
  saved (word a.stop) :: idle 5 (saved (word a.start) ::
  idle 6 (saved (word a.old) :: idle 5 (
  saved (EditInput.delta (LeafEdit.delta a.old a.data.length)) ::
  idle 40 last))))

noncomputable def slots (a : Plan) :=
  prefixSlots a (idle 7 (blank :: idle 8 (blank :: idle 10
    [blank, .dead, blank, blank, blank, blank, blank, blank])))

def tags :=
  TbTagVal.none :: .ptrTag (some 4) :: .none :: .ptrTag (some 5) ::
    List.replicate 124 TbTagVal.none

noncomputable def resume (a : Plan) (s : StateTb) :=
  { s with frames := [FrameTb.mk 1
    { defId := 0, blockIdx := 38, stmtIdx := 7, locals := slots a,
      retDst? := none, retTarget? := none } tags] }

def Replaced (a : Plan) (bs : List AllocByte) (page out : Bytes) :=
  let p := entryProgForBody program 0
  let q := EditInput.replace page bs a.index a.data
  let result := EditInput.caller out bs (.one a.data)
  ∃ s t, initStateTbWith p tbProgramMeta q = .ok s ∧
    ReachesTbWith p tbProgramMeta (resume a s) t ∧
    StepTbWith p tbProgramMeta t (.done (.returned ⟨.unit, result⟩))

end EditTail
