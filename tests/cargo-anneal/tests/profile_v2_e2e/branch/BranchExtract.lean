-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchPack

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Separator

variable {s : StateTb} {v : Val} {t : TbTagVal} {xs : Bytes}

noncomputable def retPacked (s : StateTb) (fid : Nat) (slots : List LocalSlot)
    (k : Link) (id : Nat) (tys : List MirTy) (ls : List LocalSlot) (ts : List TbTagVal)
    (v : Val) (t : TbTagVal) : StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s fid slots with
  | .error e => .fault e
  | .ok u =>
    let x := packedSlice false v
    if !entryRefsValidTb {} u.mem 0 [ty_11] [x] [] ||
        !spansPairwiseDisjoint (tbEntryValueSpans {} u.mem 0 [ty_11] [x] []) ||
        !tbReturnOwnedTreeOk [] u.mem ty_11 x then .fault .undefined
    else match tbReborrowVal u none .default_ false ty_11 x (packedTag t) {} none [] [] with
      | .error e => .fault e
      | .ok (u',t') => match writePlaceTb tys ls ts u' (localPlace 18) ty_11 x t' with
        | .error e => .fault e
        | .ok (ls',ts',after) => .step (k.atPc after id 5 0 ls' ts')

theorem returnValid (view : View s v t xs) :
    entryRefsValidTb {} s.mem 0 [ty_11] [packedSlice false v] [] = true ∧
    spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 0 [ty_11] [packedSlice false v] []) = true ∧
    tbReturnOwnedTreeOk [] s.mem ty_11 (packedSlice false v) = true := by
  let ⟨p,n,shape,_⟩ := view.data
  subst v
  refine ⟨?_,?_,?_⟩
  · have ok : refsValidInMemTb s.mem ty_11 (packedSlice false (.slicePtr p n))
        (lookupLocalFacts 0 []) (lookupPointeeSize 0 []) [] [] = .ok () := valid view
    dsimp only [entryRefsValidTb,tbRefsValidList]
    rw [ok]
    rfl
  all_goals cases p with
    | mk aid _ _ => cases aid <;> rfl

theorem extract (view : View s v t xs) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u r, execCoreCallTb {} 17 {} s (.optionUnwrap slice)
        [(ty_11,packedSlice false v)] [packedTag t] slice [] = (.ok v u.mem,r,u) ∧
      Stable s u ∧ View u v r xs := by
  let ⟨z,a,begin_,keep,top,arg⟩ := transient view.live below
  let ⟨w,r,share,pres,fresh⟩ := arg.share
  let ⟨u,end_,stable,after⟩ := endTransient (keep.trans pres.toPreserve) (pres.top top) v r
  have ok : entryRefsValidTb {} s.mem 17 [slice] [v] [] = true := view.returnValid.1
  have disjoint : spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 17 [slice] [v] []) =
      true := view.returnValid.2.1
  refine ⟨u,r,?_,stable,(view.retag (keep.trans pres.toPreserve).mem fresh).keep after⟩
  change tbUnwrapSome {} 17 [] s slice v t = _
  unfold tbUnwrapSome
  rw [view.check,ok,disjoint]
  change (match tbBeginTransientSliceCall {} {} s slice v t with
    | .error k => (CoreCallOutcome.fault k,TbTagVal.none,s)
    | .ok (fid,st1,b) =>
      match tbReborrowVal st1 none .default_ false slice v b {} none [] [] with
      | .error k => (.fault k,.none,st1)
      | .ok (st2,tag) => tbEndTransientSliceCall fid (.ok v st2.mem,tag,st2)) = _
  rw [begin_]
  dsimp only
  rw [share]
  exact end_

end Separator
end Branch
