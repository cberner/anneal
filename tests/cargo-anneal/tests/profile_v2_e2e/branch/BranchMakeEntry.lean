-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadStart
public import BranchMakeOpen

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

namespace Constructor

variable {d : Placement} {cm : CallerMemory} {raw : Bytes} {w : Option Nat}

theorem parameters (h : PageBacking (entryMemoryWithCaller cm) d raw) (w : Option Nat) :
    let st := opened cm d w
    let vs := args d w
    ∃ u t, tbRetagParamsLoop {} st (some 1) 1 types vs
        (vs.map (tbStampValFromRoots st.allocRootTags)) [] = .ok (u,[t,widthTag w]) ∧
      Preserve st u ∧ Shared u ty_2 d.page t ∧ Top u 1 [] := by
  let st := opened cm d w
  let tags := seeded cm d w
  let ⟨a,base,_⟩ := h.object
  have first : Caller.Resident (entryMemoryWithCaller cm) (address d.pid d.pos) 32 :=
    .inr ⟨d.pid,a,rfl,base.find,base.live,base.bound⟩
  have top : Top st 1 [] :=
    ⟨[],rfl,Nat.lt_succ_self 1,ReadTree.Every.nil,ReadTree.Every.nil⟩
  let t := tbStampValFromRoots st.allocRootTags d.page
  have live : Shared st ty_2 d.page t := .ptr rfl (Caller.range first tags)
  let ⟨u,y,eq,pres,shared,frame⟩ := live.enter top
  refine ⟨u,y,?_,pres,shared,frame⟩
  let stamps := [tbStampValFromRoots st.allocRootTags (optWidth w)]
  change (match tbReborrowVal st (some 1) .fnEntry true pageRef d.page t {} none [] [] with
    | .error k => Except.error k
    | .ok (z, tag) =>
      match tbRetagParamsLoop {} z (some 1) 2 [widthTy] [optWidth w] stamps [] with
      | .error k => .error k
      | .ok (z', tags) => .ok (z', tag :: tags)) = _
  rw [eq]
  unfold stamps
  cases w <;> rfl

private theorem start_eq :
    initStateTbWith prog tbProgramMeta ⟨args d w,cm⟩ =
      Caller.launch 9 body_9 cm types (args d w) (seeded cm d w) := rfl

theorem enter (h : PageBacking (entryMemoryWithCaller cm) d raw)
    (valid : ValidEntryArgsTb body_9 ⟨args d w,cm⟩) :
    ∃ s t, initStateTbWith prog tbProgramMeta ⟨args d w,cm⟩ =
      .ok ((source d w t).initial s) ∧ Shared s ty_2 d.page t ∧ Top s 1 [] ∧
      PageData s d.pid d.pos d.ptr d.len raw ∧ s.callerMem = cm ∧
      s.mem = entryMemoryWithCaller cm ∧ checkValV2 (optWidth w) widthTy = true := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith at valid
  let ⟨caller,matchArgs,refs,disjoint,_⟩ := valid
  let m := entryMemoryWithCaller cm
  let vs := args d w
  change entryRefsValidTb {} m 1 types vs [] = true at refs
  have safe : spansPairwiseDisjoint (tbEntryValueSpans {} m 1 types vs []) = true :=
    disjoint rfl
  have heap : ownedTreeOkWithVTablesV2 [] m types vs = true := by
    unfold vs args
    cases w <;> rfl
  change checkArgsMatchV2 vs types = true at matchArgs
  have width : checkValV2 (optWidth w) widthTy = true := by
    change (true && (checkValV2 (optWidth w) widthTy && true)) = true at matchArgs
    cases code : checkValV2 (optWidth w) widthTy with
    | false => rw [code] at matchArgs; cases matchArgs
    | true => rfl
  let ⟨s,t,go,keep,self,top⟩ := parameters h w
  let ⟨mem,saved,_⟩ := SharedBorrow.rooted_preserves cm
  refine ⟨s,t,?_,self,top,(buffer h w).keep keep,keep.caller.trans saved,keep.mem.trans mem,width⟩
  rw [start_eq,Caller.launch_ok caller matchArgs refs heap safe go]
  rfl

end Constructor
end Branch
