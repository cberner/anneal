-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbSteps

@[expose] public section

namespace Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

theorem eval_core {p : Program} {k : Link} {s s' s'' : StateTb}
    {id b i next : Nat} {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {body : Body} {bb : BasicBlock} {d : Nat} {ty : MirTy} {op : CoreCallOp}
    {args : List Operand} {vals : List (MirTy × Val)} {tags : List TbTagVal}
    {x : Val} {tag : TbTagVal} {old : Option Val} {facts : MiriTypeFacts}
    (hb : get p.bodies id = some body) (bbok : get body.basicBlocks b = some bb)
    (pc : i = bb.statements.length)
    (term : bb.terminator = .coreCall op args (localPlace d) (some next) .unreachable)
    (hmeta : lookupBodyTbMeta id body.tbMeta ({ bodyMeta := [] } : TbProgramMeta).bodyMeta = { localFacts := [] })
    (ha : coreCallOperandsAdmittedV2 ls op args (localPlace d) = true)
    (hm : moveDefinitelyDisjoint args (localPlace d) = true)
    (hi : callInPlaceArgsV2 ls args = false)
    (hl : localIsIndirectV2 ls d = false)
    (typ : get body.locals d = some ty)
    (ev : evalArgOperandsTb body.locals ls ts (k.atPc s id b i ls ts) args =
      .ok (vals, tags, ls₁, ts₁, s'))
    (slot : get ls₁ d = some (.immediate old))
    (recv : tbCoreRecvFacts { localFacts := [] } args vals = .ok facts)
    (exec : execCoreCallTb { localFacts := [] } d facts s' op vals tags ty body.vtables =
      (.ok x s''.mem, tag, s''))
    (write : writePlaceTb body.locals ls₁ ts₁ s'' (localPlace d) ty x tag =
      .ok (ls₂, ts₂, s'')) :
    evalStepTbWith p ({ bodyMeta := [] } : TbProgramMeta) 0 (k.atPc s id b i ls ts) =
      .step (k.atPc s'' id next 0 ls₂ ts₂) := by
  have hstep : evalStepTbWithState p ({ bodyMeta := [] } : TbProgramMeta) 0 (k.atPc s id b i ls ts) =
      evalTerminatorTb p { localFacts := [] } body bb (k.frame id b i ls ts) k.rest (k.atPc s id b i ls ts)
        p.panicStrategy p.hasLocalPanicHandler p.overflowChecks := by
    unfold get at hb bbok
    unfold evalStepTbWithState
    dsimp only [Link.atPc, Link.frame, FrameTb.mk, activeFrameBody]
    rw [hb]
    dsimp only
    rw [bbok]
    dsimp only
    have missing : Trusted.MirSemantics.getElem? bb.statements i = none := by
      rw [pc]
      have absent (stmts : List StatementKind) :
          Trusted.MirSemantics.getElem? stmts stmts.length = none := by
        induction stmts with
        | nil => rfl
        | cons _ _ h => exact h
      exact absent bb.statements
    rw [missing]
    dsimp only
    rw [pc, Nat.beq_refl, term, hmeta]
    rfl
  unfold evalStepTbWith
  rw [hstep]
  unfold evalTerminatorTb
  rw [term]
  dsimp only [Link.frame, FrameTb.mk]
  unfold get at typ slot
  simp only [ha, hm, hi, hl, typ]
  rw [ev]
  dsimp only
  rw [slot]
  dsimp only
  rw [recv]
  dsimp only
  rw [exec]
  dsimp only
  rw [write]
  rfl

theorem write_at {tys : List MirTy} {ls ls' : List LocalSlot} {ts ts' : List TbTagVal}
    {s : StateTb} {d : Nat} {ty : MirTy} {x : Val} {tag : TbTagVal} {old : Option Val}
    (hx : checkValV2 x ty = true)
    (dst : resolvePlaceDestTb tys ls ts s (localPlace d) ty = .ok (imm d, s))
    (prev : get ls d = some (.immediate old))
    (wr : set ls d (live x) = some ls') (tags : set ts d tag = some ts') :
    writePlaceTb tys ls ts s (localPlace d) ty x tag = .ok (ls', ts', s) := by
  unfold writePlaceTb
  rw [dst]
  exact write_local hx prev wr tags

end Anneal.MirWp.Borrowed
