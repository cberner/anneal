-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbCore
public import Anneal.MirWp.TbReadRef

@[expose] public section

namespace Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState

theorem overlay (s : StateTb) (fs : List FrameTb) : Stable s { s with frames := fs } :=
  ⟨⟨fun t => tags_same rfl rfl (Nat.le_refl _) t, Nat.le_refl _, Nat.le_refl _, rfl,
    rfl, rfl, rfl, rfl, fun _ _ => rfl, Origins.same rfl⟩, rfl⟩

theorem reframe (k : Link) (s : StateTb) (id b i : Nat)
    (ls : List LocalSlot) (ts : List TbTagVal) : Stable s (k.atPc s id b i ls ts) :=
  overlay _ _

theorem borrow {p : Program} {k : Link} {s : StateTb}
    {id b i : Nat} {ls ls' : List LocalSlot} {ts : List TbTagVal} {ts' : TbTagVal → List TbTagVal}
    {body : Body} {bb : BasicBlock} {src dst : Nat} {ty : MirTy}
    {v : Val} {tag : TbTagVal} {old : Option Val}
    (ref : Ref s ty v tag)
    (hb : get p.bodies id = some body) (bbok : get body.basicBlocks b = some bb)
    (pc : get bb.statements i = some (.assign (localPlace dst) (.ref .shared ⟨src, [.deref]⟩)))
    (hmeta : lookupBodyTbMeta id body.tbMeta ({ bodyMeta := [] } : TbProgramMeta).bodyMeta = { localFacts := [] })
    (vt : body.vtables = []) (same : MirTy.beq (.ref .shared ty) (.ref .shared ty) = true)
    (tyok : placeStaticTyV2 body.locals (localPlace dst) = some (.ref .shared ty))
    (dest : resolvePlaceDestTb body.locals ls ts (k.atPc s id b i ls ts)
      (localPlace dst) (.ref .shared ty) = .ok (imm dst, k.atPc s id b i ls ts))
    (source : get body.locals src = some (.ref .shared ty))
    (slot : get ls src = some (live v)) (parent : get ts src = some tag)
    (prev : get ls dst = some (.immediate old))
    (wr : set ls dst (live v) = some ls') (tags : ∀ t, set ts dst t = some (ts' t))
    (safe : checkAssignCopyHazardV2 body.locals ls s.mem (.local dst) (.ref .shared ty)
      (.ref .shared ⟨src,[.deref]⟩) = .ok ()) :
    ∃ u t, Steps p (k.atPc s id b i ls ts) (k.atPc u id b (i+1) ls' (ts' t)) ∧
      Stable s u ∧ Ref u ty v t := by
  have before := reframe k s id b i ls ts
  let ⟨u, t, run, pres, after⟩ := (ref.keep before.toPreserve).deref (dst := dst)
    source slot parent same
  refine ⟨u, t, Steps.one ?_, before.trans pres, after⟩
  rw [← vt] at run
  exact statement hb bbok pc hmeta (assign (s' := u) tyok dest run
    (write_local ref.check prev wr (tags _)) safe)

abbrev nextLink (s : StateTb) (caller : FrameTb) (rest : List FrameTb) (dst target : Nat) : Link :=
  ⟨s.nextFrameId, some (localPlace dst), some target, caller :: rest⟩

noncomputable def continuing (r : StepResult StateTb TerminalOut) : StepResult StateTb TerminalOut :=
  match tbContinueStep r with
  | .step u => .step u
  | .done (out, _) => .done out
  | .fault k => .fault k

theorem direct {p : Program} {body : Body} {args : List (MirTy × Val)}
    {s : StateTb} {tys : List MirTy} {vs : List Val} {ts : List TbTagVal}
    {id dst target : Nat} {caller : FrameTb} {rest : List FrameTb}
    (valid : Valid s.mem args tys vs) (below : Below s.nextFrameId s.tbState.frames)
    (h : Params s tys vs ts)
    (vt : p.vtables = []) (tm : lookupBodyTbMeta id body.tbMeta ({ bodyMeta := [] } : TbProgramMeta).bodyMeta = { localFacts := [] })
    (formals : (body.locals.drop 1).take body.argumentCount = tys)
    (call : evalStepTbWith p ({ bodyMeta := [] } : TbProgramMeta) 0 s = continuing
      (enterCalleeTb ({ bodyMeta := [] } : TbProgramMeta) p caller rest s id body args ts (localPlace dst) (some target))) :
    ∃ (u : StateTb) (ts' : List TbTagVal), Steps p s
      ((nextLink s caller rest dst target).atPc u id 0 0
        (initLocalsLoop body vs 0 body.locals)
        (tbInitCallLocalTags body.argumentCount ts' 0 body.locals)) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ Params u tys vs ts' := by
  let ⟨u, ts', result, pres, top, ready⟩ := enter caller rest (localPlace dst) (some target)
    vt tm formals valid below h
  refine ⟨u, ts', Steps.one ?_, pres, top, ready⟩
  rw [call, result]
  rfl

noncomputable def retDirect (s : StateTb) (fid : Nat) (slots : List LocalSlot)
    (k : Link) (id target dst : Nat) (tys : List MirTy) (ls : List LocalSlot) (ts : List TbTagVal)
    (ty : MirTy) (x : Val) (tag : TbTagVal) : StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s fid slots with
  | .error e => .fault e
  | .ok u => match writePlaceTb tys ls ts u (localPlace dst) ty x tag with
    | .error e => .fault e
    | .ok (ls', ts', v) => .step (k.atPc v id target 0 ls' ts')

theorem pop {s prior : StateTb} {p : Program} {slots : List LocalSlot}
    {k : Link} {id target dst : Nat} {tys : List MirTy} {ls ls' : List LocalSlot}
    {ts ts' : List TbTagVal} {ty : MirTy} {x : Val} {tag : TbTagVal} {old : Option Val}
    (keep : Preserve prior s) (top : Top s prior.nextFrameId prior.tbState.frames)
    (plain : ∀ u : StateTb, tbRetireSlots u slots = .ok u)
    (fit : checkValV2 x ty = true)
    (dest : ∀ u, resolvePlaceDestTb tys ls ts u (localPlace dst) ty = .ok (imm dst, u))
    (prev : get ls dst = some (.immediate old))
    (wr : set ls dst (live x) = some ls') (tags : set ts dst tag = some ts')
    (ret : evalStepTbWithState p ({ bodyMeta := [] } : TbProgramMeta) 0 s =
      retDirect s prior.nextFrameId slots k id target dst tys ls ts ty x tag) :
    ∃ u, Steps p s (k.atPc u id target 0 ls' ts') ∧ Stable prior u := by
  let ⟨u, done, stable, _⟩ := restore top plain keep rfl
  refine ⟨u, Steps.one ?_, stable⟩
  unfold evalStepTbWith
  rw [ret]
  unfold retDirect
  rw [done]
  dsimp only
  rw [write_at fit (dest u) prev wr tags]

end Anneal.MirWp.Borrowed
