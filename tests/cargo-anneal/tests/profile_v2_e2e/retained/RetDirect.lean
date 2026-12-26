-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetSource

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search.U64 (Safe Advance Progress)

variable {s : StateTb} {n : Nat} {p q : PtrVal} {l : UInt64} {ta ti : TbTagVal}

private theorem call_args {v : Val} (h : Header s.mem v n)
    (query : Ref s indicesTy (.slicePtr q l) ti) :
    Valid s.mem [(accessor,v),(Retained.indexSlice,.slicePtr q l)]
      [accessor,Retained.indexSlice] [v,.slicePtr q l] := by
  let ⟨aid,off,_,shape,_⟩ := h.count
  subst v
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · change (true && (checkValV2 (.slicePtr q l) Retained.indexSlice && true)) = true
    rw [query.check]
    rfl
  · have a : refsValidInMemTb s.mem accessor (argument aid off) (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := h.valid
    have b : refsValidInMemTb s.mem Retained.indexSlice (.slicePtr q l)
        (lookupLocalFacts (1 + 1) []) (lookupPointeeSize (1 + 1) []) [] [] = .ok () :=
      query.valid
    dsimp only [entryRefsValidTb,tbRefsValidList]
    rw [a,h.nested,b]
    rfl
  · cases q with
    | mk id off width => cases id <;> rfl
  · cases q with
    | mk id off width => cases id <;> rfl

/-- A normal MIR call transfers two shared parameters. Neither the
caller nor the backing page and index slice are changed. -/
theorem push_retained [UnitEntry] {caller : FrameTb} {rest : List FrameTb} {dst target : Nat}
    (safe : Safe s) (below : Below s.nextFrameId s.tbState.frames)
    (header : Header s.mem (.ptr p) n)
    (leaf : Shared s accessorStruct (.ptr p) ta) (query : Ref s indicesTy (.slicePtr q l) ti)
    (call : evalStepTbWith selected {} 0 s = continuing
      (enterCalleeTb {} selected caller rest s retainId retainBody
        [(accessor,.ptr p),(Retained.indexSlice,.slicePtr q l)] [ta,ti]
        (localPlace dst) (some target))) :
    ∃ u t w, let a : Arguments := ⟨nextLink s caller rest dst target,p,q,l,t,w⟩
      Steps selected s (a.atInput u) ∧ Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧
      Restorable a u u := by
  have args : Params s [accessor,Retained.indexSlice] [.ptr p,.slicePtr q l] [ta,ti] :=
    .shared leaf (.shared query.live .nil)
  let ⟨u,_,step,pres,top,ready⟩ := direct (s := s) (p := selected) (id := retainId)
    (body := retainBody) (call_args header query) below args rfl rfl rfl call
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ t _ _ _ acc tail =>
    cases tail with
    | plain bad _ => cases bad
    | @shared _ _ w _ _ _ idx last =>
      cases last
      have right := query.keep pres
      exact ⟨u,t,w,step,pres,top,.refl ⟨(header.keep pres).ref acc,
        ⟨idx,right.valid,right.check⟩,top.below⟩ (safe.enter pres top)⟩

end Removals
