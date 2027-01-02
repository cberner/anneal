-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbChoice
public import Anneal.MirWp.V2Memory.InitPlaces

@[expose] public section

namespace Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-!
Small-step rules for immediate local assignments with default Tree Borrows
type metadata. The suspended caller frames, return target and protector
frame identifier are arbitrary throughout a sequence of steps.
-/

abbrev Steps (p : Program) := ReachesTbWith p ({ bodyMeta := [] } : TbProgramMeta)

variable {p : Program} {s t u : StateTb}

theorem Steps.one (step : evalStepTbWith p ({ bodyMeta := [] } : TbProgramMeta) 0 s = .step t) : Steps p s t :=
  .tail (.refl _) (TbChoice.step_of_eval step)

theorem Steps.thenDo (first : Steps p s t) (next : Steps p t u) : Steps p s u := by
  induction next with
  | refl => exact first
  | tail _ step ih => exact .tail ih step

theorem Steps.move (step : evalStepTbWith p ({ bodyMeta := [] } : TbProgramMeta) 0 s = .step t)
    (next : Steps p t u) : Steps p s u :=
  Steps.thenDo (Steps.one step) next

structure Link where
  fid : Nat
  dest : Option Place
  target : Option BasicBlockId
  rest : List FrameTb

abbrev Link.frame (k : Link) (id b i : Nat) (ls : List LocalSlot) (ts : List TbTagVal) : FrameTb :=
  .mk k.fid ⟨id, b, i, ls, none, k.dest, k.target⟩ ts

abbrev Link.atPc (k : Link) (st : StateTb) (id b i : Nat) (ls : List LocalSlot)
    (ts : List TbTagVal) : StateTb :=
  {st with frames := k.frame id b i ls ts :: k.rest}

abbrev dead := LocalSlot.dead
abbrev unset := LocalSlot.immediate none
abbrev live (v : Val) := LocalSlot.immediate (some v)
abbrev word (n : Nat) := live (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩)
abbrev flag (b : Bool) := live (.bool b)

end Anneal.MirWp.Borrowed

namespace Anneal.MirWp.Borrowed

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

noncomputable abbrev get {α} := @Trusted.MirSemantics.getElem? α
noncomputable abbrev set {α} := @Trusted.MirSemantics.setElem? α
abbrev localPlace (i : Nat) : Place := ⟨i, []⟩
abbrev imm (i : Nat) : PlaceDestTb := ⟨.local i, none⟩

theorem write_local {ls ls' : List LocalSlot} {ts ts' : List TbTagVal}
    {t : StateTb} {d : Nat} {ty : MirTy} {x : Val} {tag : TbTagVal}
    {old : Option Val} (hx : checkValV2 x ty = true)
    (prev : get ls d = some (.immediate old))
    (wr : set ls d (live x) = some ls') (tags : set ts d tag = some ts') :
    writePlaceDestTb ls ts t (imm d) ty x tag = .ok (ls', ts', t) := by
  have h := writePlaceDestV2_immediate_ok (mem := t.mem) hx prev wr
  unfold writePlaceDestTb
  dsimp only [imm]
  unfold get at prev
  unfold set at tags
  rw [h]
  dsimp only
  rw [prev]
  dsimp only
  rw [tags]

theorem statement {p : Program} {k : Link} {s t : StateTb}
    {id b i : Nat} {ls : List LocalSlot} {ts : List TbTagVal}
    {body : Body} {bb : BasicBlock} {stmt : StatementKind}
    (hb : get p.bodies id = some body) (bbok : get body.basicBlocks b = some bb)
    (pc : get bb.statements i = some stmt)
    (hmeta : lookupBodyTbMeta id body.tbMeta ([] : List (DefId × TbTypeMeta)) = { localFacts := [] })
    (h : evalStatementTb { localFacts := [] } body (k.frame id b i ls ts) k.rest (k.atPc s id b i ls ts)
        stmt = .step t) :
    evalStepTbWith p ({ bodyMeta := [] } : TbProgramMeta) 0 (k.atPc s id b i ls ts) = .step t := by
  unfold get at hb bbok pc
  unfold evalStepTbWith evalStepTbWithState
  dsimp only [Link.atPc, Link.frame, FrameTb.mk, activeFrameBody]
  rw [hb]
  dsimp only
  rw [bbok]
  dsimp only
  rw [pc]
  dsimp only
  rw [hmeta]
  unfold Link.atPc Link.frame FrameTb.mk at h
  rw [h]
  rfl

theorem assign {b : Body} {f : FrameTb} {tail : List FrameTb}
    {s s' : StateTb} {d : Nat} {ty : MirTy} {rv : Rvalue}
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {x : Val} {tag : TbTagVal}
    (tyok : placeStaticTyV2 b.locals (localPlace d) = some ty)
    (dst : resolvePlaceDestTb b.locals f.frame.locals f.localTags s (localPlace d) ty =
      .ok (imm d, s))
    (read : evalRvalueTb { localFacts := [] } (some d) b.locals f.frame.locals f.localTags s ty rv b.vtables =
      .ok (x, tag, ls, ts, s'))
    (write : writePlaceDestTb ls ts s' (imm d) ty x tag = .ok (ls', ts', s'))
    (safe : checkAssignCopyHazardV2 b.locals f.frame.locals s.mem (.local d) ty rv = .ok ()) :
    evalStatementTb { localFacts := [] } b f tail s (.assign (localPlace d) rv) = .step {s' with
      frames := { f with frame := {f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := ls'}, localTags := ts'} :: tail} := by
  unfold evalStatementTb
  dsimp only
  rw [tyok]
  dsimp only
  rw [dst]
  dsimp only [localPlace, List.isEmpty]
  rw [show (if true = true then some d else none) = some d from rfl]
  rw [read]
  dsimp only
  rw [write]
  dsimp only [imm]
  rw [safe]
  rfl

theorem assignAt {p : Program} {k : Link} {s : StateTb}
    {id b i : Nat} {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {body : Body} {bb : BasicBlock} {d : Nat} {ty : MirTy} {rv : Rvalue}
    {x : Val} {tag : TbTagVal} {old : Option Val}
    (hb : get p.bodies id = some body) (bbok : get body.basicBlocks b = some bb)
    (pc : get bb.statements i = some (.assign (localPlace d) rv))
    (hmeta : lookupBodyTbMeta id body.tbMeta ([] : List (DefId × TbTypeMeta)) = { localFacts := [] })
    (tyok : placeStaticTyV2 body.locals (localPlace d) = some ty)
    (dst : resolvePlaceDestTb body.locals ls ts (k.atPc s id b i ls ts)
      (localPlace d) ty = .ok (imm d, k.atPc s id b i ls ts))
    (read : evalRvalueTb { localFacts := [] } (some d) body.locals ls ts (k.atPc s id b i ls ts)
      ty rv body.vtables = .ok (x, tag, ls₁, ts₁, k.atPc s id b i ls ts))
    (hx : checkValV2 x ty = true)
    (prev : get ls₁ d = some (.immediate old))
    (wr : set ls₁ d (live x) = some ls₂) (tags : set ts₁ d tag = some ts₂)
    (safe : checkAssignCopyHazardV2 body.locals ls s.mem (.local d) ty rv = .ok ()) :
    evalStepTbWith p ({ bodyMeta := [] } : TbProgramMeta) 0 (k.atPc s id b i ls ts) =
      .step (k.atPc s id b (i + 1) ls₂ ts₂) :=
  statement hb bbok pc hmeta
    (assign (s' := k.atPc s id b i ls ts) tyok dst read (write_local hx prev wr tags) safe)

end Anneal.MirWp.Borrowed
