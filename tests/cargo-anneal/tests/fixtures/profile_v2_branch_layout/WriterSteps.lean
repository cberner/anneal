-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterRules
import SharedFrame

namespace WriterSteps
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace WriterHeap

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {s : StateTb} {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
  {i : Nat} {rv : Rvalue} {ty : MirTy} {v : Val} {tv : TbTagVal} {xs ys : Slots}
  {ts us : TbTrace.Tags} {x : Heap} {m : MemoryState}

-- Reads in this fragment only change the borrow trees and tags. Thread
-- these through the actual steps, abstracting them at each continuation.
def Reads (x : Heap) (m : MemoryState) (tm : TbTypeMeta) (dst : Nat)
    (tys : List MirTy) (xs : Slots) (ts : TbTrace.Tags) (ty : MirTy)
    (rv : Rvalue) (v : Val) (tv : TbTagVal) (extra : Heap → Prop) : Prop :=
  ∀ st : StateTb, st.mem = m → ∃ y,
    evalRvalueTb tm (some dst) tys xs ts (x.apply st) ty rv [] =
        .ok (v, tv, xs, ts, y.apply st) ∧
      Valid m y ∧ Preserves x y ∧ extra y

theorem read {extra : Heap → Prop} (same : x.apply s = s)
    (mem : s.mem = m) (head : s.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨i, []⟩ rv))
    (dest : placeStaticTyV2 b.locals ⟨i, []⟩ = some ty)
    (vt : b.vtables = [])
    (rhs : Reads x m (facts mi f b) i b.locals f.frame.locals
      f.localTags ty rv v tv extra)
    (ok : checkValV2 v ty = true)
    (saved : put i f.frame.locals f.localTags v tv = some (ys, us))
    (safe : checkAssignCopyHazardV2 b.locals f.frame.locals s.mem
      (.local i) ty rv = .ok ())
    (next : ∀ y, Valid m y → Preserves x y → extra y →
      Runs p mi post (advance f rest (y.apply s) ys us)) :
    Runs p mi post s := by
  let ⟨y, step, valid, grows, other⟩ := rhs s mem
  rw [same, ← vt] at step
  exact TbTrace.assign head body block stmt dest step ok saved safe
    (next y valid grows other)

def Calls (x : Heap) (m : MemoryState) (tm : TbTypeMeta) (dst : Nat)
    (r : MiriTypeFacts) (op : CoreCallOp) (values : List (MirTy × Val))
    (ts : TbTrace.Tags) (ty : MirTy) (v : Val) (tv : TbTagVal) : Prop :=
  ∀ st : StateTb, st.mem = m → ∃ y,
    execCoreCallTb tm dst r (x.apply st) op values ts ty [] =
        (.ok v m, tv, y.apply st) ∧ Valid m y ∧ Preserves x y

theorem call {op : CoreCallOp} {args : List Operand} {target : Nat}
    {values : List (MirTy × Val)} {tags : TbTrace.Tags}
    {aa : UnwindAction} {r : MiriTypeFacts} {old : Option Val}
    (same : x.apply s = s) (mem : s.mem = m)
    (head : s.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .coreCall op args ⟨i, []⟩ (some target) aa)
    (admitted : coreCallOperandsAdmittedV2 f.frame.locals op args
      ⟨i, []⟩ = true)
    (place : (!moveDefinitelyDisjoint args ⟨i, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals i) = false)
    (dest : Trusted.MirSemantics.getElem? b.locals i = some ty)
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags s args =
      .ok (values, tags, xs, ts, s))
    (live : Trusted.MirSemantics.getElem? xs i = some (.immediate old))
    (recv : tbCoreRecvFacts (facts mi f b) args values = .ok r)
    (vt : b.vtables = [])
    (run : Calls x m (facts mi f b) i r op values tags ty v tv)
    (ok : checkValV2 v ty = true)
    (saved : put i xs ts v tv = some (ys, us))
    (next : ∀ y, Valid m y → Preserves x y →
      Runs p mi post (jump f rest (y.apply s) target ys us)) :
    Runs p mi post s := by
  let ⟨y, step, valid, grows⟩ := run s mem
  rw [same, ← vt] at step
  exact TbTrace.core head body block last term admitted place dest actual live
    recv step mem ok saved (next y valid grows)

end WriterSteps
