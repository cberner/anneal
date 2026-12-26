-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsData
public import InsReturn

@[expose] public section

namespace Insert.Make

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

variable {s : StateTb} {a : Make} {raw : Bytes} {n : Nat}

abbrev tys := [slice,widthTy,widthTy]
abbrev parameters (a : Make) := [(slice,a.page),(widthTy,a.key),(widthTy,a.val)]
abbrev labels (a : Make) := [a.loan,a.kt,a.vt]

theorem inputValid (page : View s a.page a.loan raw) (ok : WidthsOk a.fmt) :
    Valid s.mem a.parameters tys a.args := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · change (checkValV2 a.page slice && (checkValV2 (optWidth a.fmt.keyWidth) widthTy &&
      (checkValV2 (optWidth a.fmt.valueWidth) widthTy && true))) = true
    rw [page.check,ok.key,ok.val]
    rfl
  · have read : refsValidInMemTb s.mem slice a.page (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := page.ref.valid
    dsimp only [entryRefsValidTb,tbRefsValidList,tys,args]
    rw [read]
    unfold key val Make.page
    cases a.p with
    | mk id off w => cases id <;> cases a.fmt.keyWidth <;> cases a.fmt.valueWidth <;> rfl
  · unfold args key val Make.page
    cases a.p with
    | mk id off w => cases id <;> cases a.fmt.keyWidth <;> cases a.fmt.valueWidth <;> rfl
  · unfold args key val Make.page
    cases a.p with
    | mk id off w => cases id <;> cases a.fmt.keyWidth <;> cases a.fmt.valueWidth <;> rfl

theorem pushNew {caller : FrameTb} {rest : List FrameTb} {dst target : Nat}
    (page : View s a.page a.loan raw)
    (below : Below s.nextFrameId s.tbState.frames) (ok : WidthsOk a.fmt)
    (link : a.k = nextLink s caller rest dst target)
    (go : evalStepTbWith prog {} 0 s = continuing (enterCalleeTb {} prog
      caller rest s 8 body_8 a.parameters a.labels (localPlace dst) (some target))) :
    ∃ u t, let inner := {a with loan := t}
      Steps prog s (inner.initial u) ∧ Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧
      View u a.page t raw := by
  let ⟨start,prior,top⟩ := begin_frame below
  let ⟨u,t,step,keep,child,ready⟩ := (page.live.keep prior).enter top
  have transfer : tbRetagParamsLoop {} (push s) (some s.nextFrameId) 1 tys a.args a.labels [] =
      .ok (u, [t,a.kt,a.vt]) := takeParam step rfl
  let inner := {a with loan := t}
  have valid := inputValid page ok
  have call : enterCalleeTb {} prog caller rest s 8 body_8 a.parameters a.labels
      (localPlace dst) (some target) =
      .step ((nextLink s caller rest dst target).atPc u 8 0 0
        (initLocalsLoop body_8 a.args 0 body_8.locals)
        (tbInitCallLocalTags 3 [t,a.kt,a.vt] 0 body_8.locals)) := by
    unfold enterCalleeTb
    dsimp only
    rw [show prog.vtables = [] from rfl,
      show lookupBodyTbMeta 8 body_8.tbMeta ({} : TbProgramMeta).bodyMeta = {} from rfl,
      show (body_8.locals.drop 1).take body_8.argumentCount = tys from rfl,
      valid.values, valid.typed, valid.matching, valid.refs, valid.owned, valid.disjoint,start]
    dsimp only
    rw [transfer]
    rfl
  refine ⟨u,t,Steps.one ?_,prior.trans keep,ready,page.retag (prior.trans keep).mem child⟩
  rw [go,call,← link]
  change continuing (.step (a.k.atPc u 8 0 0
    (initLocalsLoop body_8 inner.args 0 body_8.locals)
    (tbInitCallLocalTags 3 [inner.loan,inner.kt,inner.vt] 0 body_8.locals))) = _
  rw [inner.ready.1,inner.ready.2]
  rfl

end Insert.Make
