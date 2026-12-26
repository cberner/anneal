-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadParams

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.ReadTree

noncomputable abbrev called (id fid : Nat) (body : Body) (dst : Place) (target : Option BasicBlockId)
    (vs : List Val) (ts : List TbTagVal) :=
  FrameTb.mk fid ⟨id, 0, 0, initLocalsLoop body vs 0 body.locals, none, some dst, target⟩
    (tbInitCallLocalTags body.argumentCount ts 0 body.locals)

/-- Static typing and memory validity are checked separately from dynamic
borrow permissions. Calls use frozen metadata and no vtables. -/
structure Valid (m : MemoryState) (args : List (MirTy × Val)) (tys : List MirTy)
    (vs : List Val) : Prop where
  values : argValues args = vs
  typed : typedArgsMatchV2 args tys = true
  matching : checkArgsMatchV2 vs tys = true
  refs : entryRefsValidTb { localFacts := [] } m 1 tys vs [] = true
  owned : ownedTreeOkWithVTablesV2 [] m tys vs = true
  disjoint : spansPairwiseDisjoint (tbEntryValueSpans { localFacts := [] } m 1 tys vs []) = true

variable {s u : StateTb} {tys : List MirTy} {vs : List Val} {ts : List TbTagVal}
  {id : Nat} {tail : List MiriFrameProtectors}

theorem enter {p : Program} {pm : TbProgramMeta} {body : Body} {args : List (MirTy × Val)}
    (caller : FrameTb) (rest : List FrameTb) (dst : Place) (target : Option BasicBlockId)
    (vt : p.vtables = []) (tm : lookupBodyTbMeta id body.tbMeta pm.bodyMeta = { localFacts := [] })
    (formals : (body.locals.drop 1).take body.argumentCount = tys)
    (valid : Valid s.mem args tys vs) (below : Below s.nextFrameId s.tbState.frames)
    (h : Params s tys vs ts) :
    ∃ u : StateTb, ∃ ts', enterCalleeTb pm p caller rest s id body args ts dst target =
        .step {u with frames := called id s.nextFrameId body dst target vs ts' :: caller :: rest} ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ Params u tys vs ts' := by
  let ⟨v, tags, retag, keep, top, ready⟩ := Params.push below h
  have start := (begin_frame below).1
  refine ⟨v, tags, ?_, keep, top, ready⟩
  unfold enterCalleeTb
  dsimp only
  rw [vt, tm, formals, valid.values, valid.typed, valid.matching, valid.refs, valid.owned,
    valid.disjoint, start]
  dsimp only
  rw [retag]
  rfl

theorem restore (top : Top s id tail) {slots : List LocalSlot}
    (plain : ∀ st : StateTb, tbRetireSlots st slots = .ok st)
    (prior : Preserve u s) (frames : u.tbState.frames = tail) :
    ∃ v, tbExitFrameAndClean s id slots = .ok v ∧ Stable u v ∧ Preserve s v := by
  let ⟨v, done, keep, eq⟩ := clean top plain
  exact ⟨v, done, ⟨prior.trans keep, eq.trans frames.symm⟩, keep⟩

end Anneal.MirWp.ReadState
