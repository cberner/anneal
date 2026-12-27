-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterLive
-- Reuse the equations for evalTerminatorV2 from the control-flow
-- proofs. Both imports reach the edit and removal tests.
import Anneal.MirSymExec.V2.Program.Control

namespace TbTrace
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem testV2 {tys : List MirTy} {ls : Slots} {i : Nat}
    {flag : Bool} (ty : Trusted.MirSemantics.getElem? tys i = some .bool)
    (value : Trusted.MirSemantics.getElem? ls i = some (slot (.bool flag)))
    (mem : MemoryState) :
    evalPrimitiveOperandV2 tys ls mem (.move ⟨i, []⟩) =
      .ok (.bool flag, ls.set i (.immediate none), mem) := by
  dsimp only [evalPrimitiveOperandV2, evalOperandToSlotV2, readPlaceV2]
  rw [ty, value]
  dsimp only [slot]
  rw [LeafSlice.setLive value]
  rfl

theorem testFlag {p : Program} {mi : TbProgramMeta} {st : StateTb}
    {post : TerminalOut → Prop} {f : FrameTb} {rest : List FrameTb}
    {b : Body} {bb : BasicBlock} {i yes no : Nat} {flag : Bool}
    (head : st.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (last : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx = none)
    (len : bb.statements.length = f.frame.stmtIdx)
    (term : bb.terminator = .switchInt (.move ⟨i, []⟩)
      ⟨[(BitVec.ofNat 128 0, no)], yes⟩)
    (ty : Trusted.MirSemantics.getElem? b.locals i = some .bool)
    (val : Trusted.MirSemantics.getElem? f.frame.locals i =
      some (slot (.bool flag)))
    (empty : Trusted.MirSemantics.getElem? f.localTags i = some .none)
    (next : Runs p mi post (jump f rest st (if flag then yes else no)
      (f.frame.locals.set i (.immediate none)) f.localTags)) :
    Runs p mi post st := by
  refine .step ?_ next
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, last,
    len, Nat.beq_refl]
  dsimp only [evalTerminatorTb]
  rw [term]
  dsimp only [evalPrimitiveOperandTb]
  rw [moved ty (by rfl) val empty, unchanged empty]
  simp only [ite_true, isPrimitiveReadableTy,
    evalTerminatorV2, term, testV2 ty val st.mem]
  cases flag <;> rfl

end TbTrace
