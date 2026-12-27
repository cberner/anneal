-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import SizeStart

@[expose] public section

namespace SizeQuery

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState Anneal.MirWp.Queries Captured

abbrev queryParent (p : PtrVal) (t : TbTagVal) :=
  root.frame 0 0 2 (slots p unset) (tags t .none)
noncomputable abbrev entered (fid : Nat) (p : PtrVal) (t : TbTagVal) :=
  called 1 fid body_1 (localPlace 0) (some 1) [key p] [t]
noncomputable abbrev topCall (u : StateTb) (fid : Nat) (p : PtrVal) (t child : TbTagVal) :=
  { u with frames := [entered fid p child,queryParent p t] }
abbrev value : Val := .scalar ⟨.isize,false,BitVec.ofNat 128 4096⟩
abbrev results (p : PtrVal) := [live value,live (key p)]
abbrev completed (s : StateTb) (p : PtrVal) (tag : TbTagVal) :=
  root.atPc s 0 1 0 (results p ++ [unset]) (tags tag .none)
noncomputable abbrev resuming (u : StateTb) (fid : Nat) (p : PtrVal) (t child : TbTagVal) :=
  let f := entered fid p child
  {u with frames := [{f with frame := {f.frame with locals := results p}},queryParent p t]}

variable {s u : StateTb} {p : PtrVal} {t child loan : TbTagVal} {cm : CallerMemory}

theorem dispatch : startQueryTb prog (calling s p t loan) = some (body_1,
    tbContinueStep (enterCalleeTb {bodyMeta := []} prog (queryParent p t) []
      (calling s p t loan) 1 body_1 [(tokenRef,key p)] [loan] (localPlace 0) (some 1))) := rfl

noncomputable def toStep (res : StepResult StateTb (TerminalOut × StateTb)) :
    StepResult StateTb TerminalOut :=
  match res with
  | .step z => .step z
  | .fault k => .fault k
  | .done _ => .fault .unsupported

theorem resume (fid : Nat) :
    returnQueryTb prog body_1 (topCall s fid p t child) (entered fid p child)
        (queryParent p t) [] value =
      toStep (retDirect (resuming s fid p t child) fid (results p) root 0 1 0 body_0.locals
        (slots p unset) (tags t .none) (.int .isize false) value .none) := rfl

theorem restoreAnswer (prior : Preserve s u) (top : Top u s.nextFrameId s.tbState.frames)
    (c : TbTagVal) :
    ∃ z, Stable s z ∧
      returnQueryTb prog body_1 (topCall u s.nextFrameId p t c) (entered s.nextFrameId p c)
        (queryParent p t) [] value = .step (completed z p t) := by
  let last := resuming u s.nextFrameId p t c
  have prep : Stable u last := overlay _ _
  let ⟨z,done,stable,_⟩ := restore (prep.top top) (slots := results p)
    (fun _ => rfl) (prior.trans prep.toPreserve) rfl
  have store : writePlaceTb body_0.locals (slots p unset) (tags t .none) z (localPlace 0)
      (.int .isize false) value .none = .ok (results p ++ [unset],tags t .none,z) := by
    exact write_at rfl rfl rfl rfl rfl
  refine ⟨z,stable,?_⟩
  rw [resume]
  unfold retDirect
  rw [done]
  dsimp only
  rw [store]
  rfl

theorem invoke (h : ValidEntryArgsTb body_0 ⟨[key p],cm⟩)
    (mem : s.mem = entryMemoryWithCaller cm) (ref : Ref s token (key p) loan)
    (top : Top s 1 []) (tag : TbTagVal) :
    ∃ z, Stable s z ∧ Exact contracts prog (calling s p tag loan) (.step (completed z p tag)) := by
  let cur := calling s p tag loan
  let parent := queryParent p tag
  have ready : Stable s cur := overlay _ _
  have args : Params cur sig [key p] [loan] :=
    .shared (ref.live.keep ready.toPreserve) .nil
  have valid : Valid cur.mem [(tokenRef,key p)] sig [key p] := by
    rw [ready.mem,mem]
    exact usable h
  let ⟨v,ts,pushed,keep,top',params⟩ := ReadState.enter (pm := { bodyMeta := [] })
    (s := cur) (p := prog) (id := 1) (body := body_1) parent [] (localPlace 0) (some 1)
    rfl rfl rfl valid top.below args
  change Params v [tokenRef] [key p] ts at params
  cases params with
  | plain bad _ => cases bad
  | @shared _ _ c _ _ _ _ tail =>
    cases tail
    let callee := entered s.nextFrameId p c
    let next := topCall v s.nextFrameId p tag c
    have eq : (⟨next.mem.allocations⟩ : CallerMemory) = cm := by
      have same : Preserve s next :=
        (ready.toPreserve.trans keep).trans (overlay _ _).toPreserve
      rw [same.mem,mem]
      rfl
    let ⟨z,same,done⟩ := restoreAnswer (p := p) (t := tag) (ready.toPreserve.trans keep) top' c
    have call : startQueryTb prog cur = some (body_1,.step next) := by
      rw [dispatch,pushed]
      rfl
    have sel : stubForV2 body_1 contracts = some (observation body_1.identity tokenLayout answer) := rfl
    refine ⟨z,same,Exact.query (f := callee) (caller := parent) (rest := [])
      (vs := [key p]) rfl call rfl sel rfl rfl ?_ ?_ done⟩
    · rw [eq]
      exact h
    · rw [eq]
      exact ⟨rfl,h.1,rfl,rfl,rfl,rfl⟩

end SizeQuery
