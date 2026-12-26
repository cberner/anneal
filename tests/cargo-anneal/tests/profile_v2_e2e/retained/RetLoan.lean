-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValidity

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

variable {a : Arguments} {s t u : StateTb} {env id j : Nat} {parent child tag final : TbTagVal}
  {item : PtrVal} {b d : MiriTbState}

theorem item_range (h : Ref s indicesTy a.slice parent)
    (alloc : a.q.allocId = some id) (address : item.allocId = some id)
    (data : Stored s.mem id item.offsetBytes.toNat unsigned (usize j)) : Range s item parent 8 := by
  let ⟨entry,base,_⟩ := data
  cases h.live with
  | slice _ range =>
    cases range with
    | empty no => rw [alloc] at no; cases no
    | backed got key loan _ _ =>
      rw [alloc] at got
      cases got
      exact .backed address key loan base.find base.bound

theorem share_item (range : Range s item parent 8) (address : item.allocId = some id)
    (different : env ≠ id) (owns : Exclusive.Owns s env j) :
    ∃ t tag, tbReborrowVal s none .default_ false itemTy (.ptr item) parent {} none [] [] =
      .ok (t,tag) ∧ Stable s t ∧ Range t item tag 8 ∧ Exclusive.Owns t env j := by
  let ⟨t,tag,step,stable,live⟩ := range.share false
  have far := (tbReborrowOnePtr_preserves_other_alloc _ _ _ _ _ _ _ _ _ _ _ _ _ _
    address (no_beq (Ne.symm different)) step).2
  exact ⟨t,tag,step,stable,live,owns.keep stable.fresh far⟩

abbrev newTag (s : StateTb) := TbTagVal.ptrTag (some s.nextTag)
abbrev protectedTag (s : StateTb) := TbTagVal.ptrTag (some (s.nextTag + 1))

theorem borrow_env {r : Nat} (root : tbLookupRootTag env s.allocRootTags = some r)
    (step : tbReborrowOnePtr t none .default_ false .mutable false (Exclusive.ptr env)
      (.ptrTag (some r)) {} 8 = .ok (Exclusive.adopt t b,newTag t)) :
    tbReborrowVal t none .default_ false mutEnv (envArg env)
      (tbStampValFromRoots s.allocRootTags (envArg env)) {} none [] [] =
      .ok (Exclusive.adopt t b,newTag t) := by
  change tbReborrowOnePtr t none .default_ false .mutable false (Exclusive.ptr env)
    (.ptrTag (tbLookupRootTag env s.allocRootTags)) {} 8 = _
  rw [root,step]

private theorem retag (start : tbReborrowOnePtr (push (Exclusive.adopt t b))
      (some t.nextFrameId) .fnEntry true .mutable false (Exclusive.ptr env)
      (newTag t) {} 8 = .ok (Exclusive.enter t b d,protectedTag t))
    (next : tbReborrowOnePtr (Exclusive.enter t b d) (some t.nextFrameId) .fnEntry true
      .shared false item tag {} 8 = .ok (u,final)) :
    tbRetagParamsLoop {} (push (Exclusive.adopt t b)) (some t.nextFrameId) 1
      [mutEnv,itemTy] (callbackValues env item) [newTag t,tag] [] =
      .ok (u,[protectedTag t,final]) := by
  have first : tbReborrowVal (push (Exclusive.adopt t b)) (some t.nextFrameId)
      .fnEntry true mutEnv (envArg env) (newTag t) (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] = _ := start
  have second : tbReborrowVal (Exclusive.enter t b d) (some t.nextFrameId)
      .fnEntry true itemTy (.ptr item) tag (lookupLocalFacts (1+1) []) (lookupPointeeSize (1+1) []) [] [] = _ := next
  dsimp only [tbRetagParamsLoop,callbackValues]
  rw [first]
  dsimp only
  rw [second]

theorem closure_call [UnitEntry] (a : Arguments) (parent child : TbTagVal) (i acc : Nat)
    (valid : Valid t.mem (callbackArgs env item) [mutEnv,itemTy] (callbackValues env item))
    (openFrame : miriBeginFrame b t.nextFrameId = .ok (push (Exclusive.adopt t b)).tbState)
    (start : tbReborrowOnePtr (push (Exclusive.adopt t b))
      (some t.nextFrameId) .fnEntry true .mutable false (Exclusive.ptr env)
      (newTag t) {} 8 = .ok (Exclusive.enter t b d,protectedTag t))
    (next : tbReborrowOnePtr (Exclusive.enter t b d) (some t.nextFrameId) .fnEntry true
      .shared false item tag {} 8 = .ok (u,final)) :
    let m := a.site parent child env
    let c := Site.invoke m t.nextFrameId i acc item (protectedTag t) final
    m.enter (Exclusive.adopt t b) i acc item (newTag t) tag = .step (c.input u) := by
  let m := a.site parent child env
  let f := m.frame (some (m.pending i acc))
  let c := Site.invoke m t.nextFrameId i acc item (protectedTag t) final
  change enterCalleeTb {} selected f a.k.rest (Exclusive.adopt t b) callbackId callbackBody
    (callbackArgs env item) [newTag t,tag] m.dst (some m.target) = .step (c.input u)
  have formals : (callbackBody.locals.drop 1).take callbackBody.argumentCount = [mutEnv,itemTy] := rfl
  have vt : selected.vtables = [] := rfl
  have tm : lookupBodyTbMeta callbackId callbackBody.tbMeta ({} : TbProgramMeta).bodyMeta = {} := rfl
  unfold enterCalleeTb
  dsimp only
  rw [vt,tm,formals,valid.values,valid.typed,valid.matching]
  have initial : (Exclusive.adopt t b).mem = t.mem := rfl
  rw [initial,valid.refs,valid.owned,valid.disjoint]
  rw [openFrame]
  dsimp only
  rw [retag start next]
  rfl

end Removals
