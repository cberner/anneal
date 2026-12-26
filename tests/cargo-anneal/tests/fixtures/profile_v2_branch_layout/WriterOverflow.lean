-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import WriterLive
import SharedUse

namespace TbTrace
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec
open SharedUse (usize)

variable {ls : Slots} {ts : TbTrace.Tags} {n i : Nat}

private theorem getSet {i : Nat} {old : LocalSlot}
    (live : Trusted.MirSemantics.getElem? ls i = some old) (v : LocalSlot) :
    Trusted.MirSemantics.getElem? (ls.set i v) i = some v := by
  induction ls generalizing i with
  | nil => cases live
  | cons a ls ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih live

private theorem flag {tys : List MirTy} {st : StateTb}
    (ty : Trusted.MirSemantics.getElem? tys i =
      some (.tuple [usize, .bool]))
    (val : Trusted.MirSemantics.getElem? ls i =
      some (slot (.tuple [word n, .bool false])))
    (empty : Trusted.MirSemantics.getElem? ts i = some .none) :
    evalPrimitiveOperandTb tys ls ts st (.move ⟨i, [.field 1 .bool]⟩) =
      .ok (.bool false, ls.set i (.partialTuple [some (word n), none]),
        ts, st) := by
  let xs := ls.set i (.partialTuple [some (word n), none])
  have moved : readPlaceV2 tys ls st.mem true
      ⟨i, [.field 1 .bool]⟩ = .ok (.bool, some (.bool false), xs, st.mem) := by
    dsimp only [readPlaceV2]
    rw [ty, val]
    change (match Trusted.MirSemantics.setElem? ls i
        (.partialTuple [some (word n), none]) with
      | some ys => Except.ok (MirTy.bool, some (Val.bool false), ys, st.mem)
      | none => .error FaultKind.unsupported) = _
    rw [LeafSlice.setLive val]
  have read : evalPrimitiveOperandTb tys ls ts st
      (.move ⟨i, [.field 1 .bool]⟩) = .ok (.bool false, xs, ts, st) := by
    simp only [evalPrimitiveOperandTb, evalOperandToSlotTb, readPlaceTb, ty,
      val, empty, slot, Bool.and_false, ite_bool_false (b := false) rfl,
      tbTouchIndexProjs, resolveIndexProjsV2, consResolvedProjV2,
      moved, Option.getD, xs, getSet val]
    rfl
  exact read

-- Redb checks each address operation for overflow before extracting
-- the computed usize. Consume exactly the flag, preserving the value.
theorem overflow {p : Program} {mi : TbProgramMeta}
    {post : TerminalOut → Prop} {stop : StateTb → Prop} {st : StateTb}
    {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
    {op : BinOp} {target : Nat}
    (head : st.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (last : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx = none)
    (len : bb.statements.length = f.frame.stmtIdx)
    (term : bb.terminator = .assert (.move ⟨i, [.field 1 .bool]⟩)
      false (.overflow op) target .unreachable)
    (ty : Trusted.MirSemantics.getElem? b.locals i =
      some (.tuple [usize, .bool]))
    (val : Trusted.MirSemantics.getElem? f.frame.locals i =
      some (slot (.tuple [word n, .bool false])))
    (empty : Trusted.MirSemantics.getElem? f.localTags i = some .none)
    (next : Chain p mi post stop (jump f rest st target
      (f.frame.locals.set i (.partialTuple [some (word n), none])) f.localTags)) :
    Chain p mi post stop st := by
  refine .step ?_ next
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block,
    last, len, Nat.beq_refl, evalTerminatorTb, term, flag ty val empty]
  rfl

-- The assert has already moved field 1. Moving field 0 empties the
-- whole local, so the interpreter also clears its tag.
theorem moveSum {tys : List MirTy} {n i : Nat} {dst : Option Nat} {st : StateTb}
    (ty : Trusted.MirSemantics.getElem? tys i =
      some (.tuple [usize, .bool]))
    (val : Trusted.MirSemantics.getElem? ls i =
      some (.partialTuple [some (word n), none]))
    (empty : Trusted.MirSemantics.getElem? ts i = some .none) :
    evalRvalueTb {} dst tys ls ts st usize
      (.use (.move ⟨i, [.field 0 usize]⟩)) [] =
        .ok (word n, .none, ls.set i (.immediate none), ts, st) := by
  have moved : readPlaceV2 tys ls st.mem true
      ⟨i, [.field 0 usize]⟩ =
      .ok (usize, some (word n), ls.set i (.immediate none), st.mem) := by
    dsimp only [readPlaceV2]
    rw [ty, val]
    change (match Trusted.MirSemantics.setElem? ls i (.immediate none) with
      | some xs => Except.ok (usize, some (word n), xs, st.mem)
      | none => .error FaultKind.unsupported) = _
    rw [LeafSlice.setLive val]
  have read : readPlaceTb tys ls ts st true ⟨i, [.field 0 usize]⟩ =
      .ok (usize, some (word n), .none, ls.set i (.immediate none), ts,
        st) := by
    simp only [readPlaceTb, ty, val, empty, Bool.and_false,
      ite_bool_false (b := false) rfl, tbTouchIndexProjs,
      resolveIndexProjsV2, consResolvedProjV2, moved, Option.getD,
      getSet val, LeafSlice.setLive empty, unchanged empty]
    rfl
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [read]
  rfl

end TbTrace
