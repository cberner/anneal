-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchContext
import SharedMethod

namespace BranchCall
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec BranchMir TbTrace
open BranchInput SharedHeap SharedUse SharedFrame SharedReturn SharedArith

open BranchContext SharedCall

abbrev actual := SharedMethod.actual 3
abbrev params := SharedMethod.params ty_2
abbrev tags := SharedCall.argTags
abbrev Method := SharedMethod.Method program ty_2
noncomputable abbrev Call :=
  SharedMethod.Call program tbProgramMeta 3 ty_2 Live

theorem refs {d : Data} {s : StateTb} (h : Ready d s) (index : Option Nat) :
    entryRefsValidTb {} s.mem 1 (params index) (actual index) [] = true := by
  have base := h.entry.2.2.1
  rw [h.mem, h.caller]
  cases index <;> exact base

theorem typed {index : Option Nat} (small : PageInput.fits index) :
    checkArgsMatchV2 (actual index) (params index) = true :=
  SharedMethod.typed rfl small

variable {d : Data} {s u : StateTb} {x : Loans} {t tagId root fn : Nat}
  {b : Body} {index : Option Nat} {ty : MirTy} {v : Val} {tv : TbTagVal}
  {post : TerminalOut → Prop} {f : FrameTb} {rest : List FrameTb}
  {parent : Body} {bb : BasicBlock} {dst target : Nat} {args : List Operand}
  {aa : UnwindAction} {old : Option Val} {xs ys : Slots} {ts us : TbTrace.Tags}

theorem invoke (h : Ready d s) (live : Live s x t) (known : x.known 3 tagId)
    (cert : Call s fn b index ty v tv)
    (head : u.frames = f :: rest) (same : x.apply {s with frames := u.frames} = u)
    (body : activeFrameBody (entryProgForBody program root) f.frame =
      some parent)
    (block : Trusted.MirSemantics.getElem? parent.basicBlocks
      f.frame.blockIdx = some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .call fn args ⟨dst, []⟩ (some target) aa)
    (unwind : callUnwindAllowedV2 program.panicStrategy aa = true)
    (place : (!moveDefinitelyDisjoint args ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? parent.locals dst = some ty)
    (pending : f.pending = none)
    (operands : evalArgOperandsTb parent.locals f.frame.locals f.localTags
      u args = .ok (typedArgs 3 ty_2 index, argTags tagId index, xs, ts, u))
    (out : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (saved : put dst xs ts v tv = some (ys, us))
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs (entryProgForBody program root) tbProgramMeta post
        (jump f rest (z.apply s) target ys us)) :
    Runs (entryProgForBody program root) tbProgramMeta post u := by
  refine SharedMethod.invoke live.valid known h.receiver rfl rfl rfl
    ?_ ?_ rfl ?_ ?_ ?_ cert head same body block last term unwind place
    dest pending operands out saved next
  · exact refs h index
  · cases index <;> rfl
  · cases index <;> rfl
  · cases index <;> rfl
  · intro y ok active
    exact ⟨ok, active.tagged, active.keep _ _ live.page,
      active.keep _ _ live.wrapper⟩

end BranchCall
