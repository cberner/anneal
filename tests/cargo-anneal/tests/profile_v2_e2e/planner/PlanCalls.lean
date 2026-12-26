-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanFrame
public import Anneal.MirWp.TbCalls

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

/-- Calls with scalar and Option<usize> parameters have no pointee
retags. Preserve the actual aggregate tags supplied by the caller. -/
theorem plain {s : StateTb} {pr : Program} {body : Body}
    {args : List (MirTy × Val)} {tys : List MirTy} {vs : List Val} {ts : List TbTagVal}
    {id dst target : Nat} {caller : FrameTb} {rest : List FrameTb}
    (valid : Valid s.mem args tys vs) (below : Below s.nextFrameId s.tbState.frames)
    (vt : pr.vtables = []) (tm : lookupBodyTbMeta id body.tbMeta ({} : TbProgramMeta).bodyMeta = {})
    (formals : (body.locals.drop 1).take body.argumentCount = tys)
    (retag : tbRetagParamsLoop {} (push s) (some s.nextFrameId) 1 tys vs ts [] = .ok (push s,ts))
    (call : evalStepTbWith pr {} 0 s = continuing
      (enterCalleeTb {} pr caller rest s id body args ts (localPlace dst) (some target))) :
    Steps pr s ((nextLink s caller rest dst target).atPc (push s) id 0 0
      (initLocalsLoop body vs 0 body.locals)
      (tbInitCallLocalTags body.argumentCount ts 0 body.locals)) ∧
    Preserve s (push s) ∧ Top (push s) s.nextFrameId s.tbState.frames := by
  let ⟨start,pres,top⟩ := begin_frame below
  refine ⟨.one ?_,pres,top⟩
  rw [call]
  unfold enterCalleeTb
  dsimp only
  rw [vt,tm,formals,valid.values,valid.typed,valid.matching,valid.refs,valid.owned,
    valid.disjoint,start]
  dsimp only
  rw [retag]
  rfl

namespace Frame

abbrev widthId (f : Frame) := if f.fixed then 9 else 6
abbrev widthBody (f : Frame) := if f.fixed then body_9 else body_6
abbrev widthTy := MirTy.option unsigned

abbrev widthInput (f : Frame) (k : Link) (s : StateTb) :=
  k.atPc s f.widthId 0 0 (if f.fixed then [unset,dead] else [unset])
    (if f.fixed then [.none,.none] else [.none])

abbrev widthResult (f : Frame) :=
  if f.fixed then [live f.widthVal,dead] else [live f.widthVal]

abbrev widthOut (f : Frame) (k : Link) (s : StateTb) :=
  k.atPc s f.widthId (if f.fixed then 1 else 0) (if f.fixed then 2 else 1) f.widthResult
    (if f.fixed then [f.widthTag,.none] else [f.widthTag])

/-- The byte slice method returns None. The u64 method computes Some(8)
by invoking size_of::<u64> on the target. -/
theorem widthSteps (f : Frame) (k : Link) (s : StateTb) :
    Steps f.prog (f.widthInput k s) (f.widthOut k s) := by
  cases f with
  | mk kind link helper p q len t x y =>
    cases kind
    · exact .one rfl
    · let pr := { program with entryDefId := 2 }
      let pc := fun b i ls => k.atPc s 9 b i ls [.none,.none]
      have a : Steps pr (pc 0 0 [unset,dead]) (pc 0 1 [unset,unset]) := .one rfl
      have b : Steps pr (pc 0 1 [unset,unset]) (pc 1 0 [unset,word 8]) := .one rfl
      let out := live (.optionVal (some (usize 8)))
      let tags := [TbTagVal.some .none,TbTagVal.none]
      have c : Steps pr (pc 1 0 [unset,word 8]) (k.atPc s 9 1 1 [out,unset] tags) := .one rfl
      exact a.thenDo (b.thenDo (c.thenDo (.one rfl)))

theorem readWidth (f : Frame) {s : StateTb} {b pc dst target : Nat}
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal}
    (below : Below s.nextFrameId s.tbState.frames)
    (go : evalStepTbWith f.prog {} 0 s = continuing (enterCalleeTb {} f.prog
      (f.k.frame f.id b pc ls ts) f.k.rest s f.widthId f.widthBody [] []
      (localPlace dst) (some target)))
    (dest : ∀ u, resolvePlaceDestTb f.method.locals ls ts u (localPlace dst) widthTy =
      .ok (imm dst,u))
    (prev : get ls dst = some unset) (wr : set ls dst (live f.widthVal) = some ls')
    (tags : set ts dst f.widthTag = some ts')
    (ret : let k := nextLink s (f.k.frame f.id b pc ls ts) f.k.rest dst target
      let st := f.widthOut k (push s)
      evalStepTbWithState f.prog {} 0 st =
        retDirect st s.nextFrameId f.widthResult f.k f.id target dst f.method.locals
          ls ts widthTy f.widthVal f.widthTag) :
    ∃ u, Steps f.prog s (f.k.atPc u f.id target 0 ls' ts') ∧ Stable s u := by
  let k := nextLink s (f.k.frame f.id b pc ls ts) f.k.rest dst target
  have valid : Valid s.mem [] [] [] := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  let ⟨enter,pres,top⟩ := plain (pr := f.prog) (body := f.widthBody) (id := f.widthId) (ts := [])
    valid below rfl (by cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl)
    (by cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl) rfl go
  have start : Steps f.prog s (f.widthInput k (push s)) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact enter
  let last := f.widthOut k (push s)
  have overlay : Stable (push s) last := overlay _ _
  let ⟨z,leave,same⟩ := pop (pres.trans overlay.toPreserve) (overlay.top top)
    (slots := f.widthResult) (ty := widthTy) (x := f.widthVal)
    (fun _ => by cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl)
    (by cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl) dest prev wr tags ret
  exact ⟨z,start.thenDo ((f.widthSteps k (push s)).thenDo leave),same⟩

end Frame
end Removals.Plan
