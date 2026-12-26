-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterReference

namespace TbTrace
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock} {i : Nat}
  {ty : MirTy} {s : StateTb}

theorem unchanged {α : Type} {xs : List α} {a : α}
    (h : Trusted.MirSemantics.getElem? xs i = some a) :
    xs.set i a = xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons v vs ih =>
    cases i with
    | zero => cases h; rfl
    | succ j => exact congrArg (List.cons v) (ih h)

-- A long run of StorageLive statements would build nested matches on
-- every preceding list update. Use one List.set for the immediate slot
-- and keep the unchanged tag list.
theorem allocate (head : s.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.storageLive i))
    (typeAt : Trusted.MirSemantics.getElem? b.locals i = some ty)
    (dead : Trusted.MirSemantics.getElem? f.frame.locals i = some .dead)
    (cleared : Trusted.MirSemantics.getElem? f.localTags i = some .none)
    (next : Runs p mi post (advance f rest s
      (f.frame.locals.set i (liveUninitSlot ty)) f.localTags)) :
    Runs p mi post s := by
  refine .step ?_ next
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, stmt,
    evalStatementTb, typeAt, dead, LeafSlice.setLive dead,
    LeafSlice.setLive cleared, unchanged cleared]
  rfl

theorem discard {old : Option Val} {tv : TbTagVal}
    (head : s.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.storageDead i))
    (nonzero : Nat.beq i 0 = false)
    (live : Trusted.MirSemantics.getElem? f.frame.locals i =
      some (.immediate old))
    (tags : Trusted.MirSemantics.getElem? f.localTags i = some tv)
    (next : Runs p mi post (advance f rest s
      (f.frame.locals.set i .dead) (f.localTags.set i .none))) :
    Runs p mi post s := by
  refine .step ?_ next
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, stmt,
    evalStatementTb, nonzero, live, LeafSlice.setLive live,
    LeafSlice.setLive tags]
  rfl

variable {tys : List MirTy} {ls : Slots} {ts : Tags} {v : Val} {tv : TbTagVal}

theorem moved (typeAt : Trusted.MirSemantics.getElem? tys i = some ty)
    (valid : isSupportedTbLocalTy ty = true)
    (val : Trusted.MirSemantics.getElem? ls i = some (slot v))
    (tags : Trusted.MirSemantics.getElem? ts i = some tv) :
    evalOperandToSlotTb tys ls ts s (.move ⟨i, []⟩) =
      .ok (ty, some v, tv, ls.set i (liveUninitSlot ty), ts.set i .none, s) := by
  dsimp only [evalOperandToSlotTb, readPlaceTb]
  rw [typeAt, val, tags]
  dsimp only [slot]
  rw [LeafSlice.setLive val, LeafSlice.setLive tags, valid]
  rfl

theorem argument {args : List Operand} {vals : List (MirTy × Val)}
    {tvs : Tags} {xs : Slots} {us : Tags}
    (typeAt : Trusted.MirSemantics.getElem? tys i = some ty)
    (valid : isSupportedTbLocalTy ty = true)
    (val : Trusted.MirSemantics.getElem? ls i = some (slot v))
    (tags : Trusted.MirSemantics.getElem? ts i = some tv)
    (more : evalArgOperandsTb tys (ls.set i (liveUninitSlot ty))
      (ts.set i .none) s args = .ok (vals, tvs, xs, us, s)) :
    evalArgOperandsTb tys ls ts s (.move ⟨i, []⟩ :: args) =
      .ok ((ty, v) :: vals, tv :: tvs, xs, us, s) := by
  rw [evalArgOperandsTb, moved typeAt valid val tags]
  dsimp only
  rw [more]

end TbTrace
