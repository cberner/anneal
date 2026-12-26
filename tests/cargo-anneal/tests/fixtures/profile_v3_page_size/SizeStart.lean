-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import SizeInput

@[expose] public section

namespace SizeQuery

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState Anneal.MirWp.Queries Captured

variable {cm : CallerMemory} {p : PtrVal} {s : StateTb} {tag : TbTagVal}

abbrev slots (ptr : PtrVal) (x : LocalSlot) := [unset,live (key ptr),x]
abbrev tags (t child : TbTagVal) := [TbTagVal.none,t,child]
abbrev initial (st : StateTb) (ptr : PtrVal) (t : TbTagVal) :=
  root.atPc st 0 0 0 (slots ptr dead) (tags t .none)
abbrev calling (st : StateTb) (ptr : PtrVal) (t loan : TbTagVal) :=
  root.atPc st 0 0 2 (slots ptr (live (key ptr))) (tags t loan)

noncomputable abbrev opened (mem : CallerMemory) (ptr : PtrVal) :=
  start mem (tbSeedEntryMemTags (SharedBorrow.rooted mem).allocRootTags
    (entryMemoryWithCaller mem) sig [key ptr] [] [])

theorem usable (h : ValidEntryArgsTb body_0 ⟨[key p],cm⟩) :
    Valid (entryMemoryWithCaller cm) [(tokenRef,key p)] sig [key p] :=
  ⟨rfl,rfl,h.2.1,h.2.2.1,h.2.2.2.2,h.2.2.2.1 rfl⟩

theorem begin (h : ValidEntryArgsTb body_0 ⟨[key p],cm⟩) :
    ∃ st tag, initStateTbWith prog tbProgramMeta ⟨[key p],cm⟩ = .ok (initial st p tag) ∧
      st.mem = entryMemoryWithCaller cm ∧ st.callerMem = cm ∧ Top st 1 [] ∧
      Ref st token (key p) tag := by
  let m := entryMemoryWithCaller cm
  let st := opened cm p
  let vs := [key p]
  let ready := usable h
  have good := pointer ready.refs
  have top : Top st 1 [] :=
    ⟨[],rfl,Nat.lt_succ_self 1,ReadTree.Every.nil,ReadTree.Every.nil⟩
  have params : Params st sig vs (vs.map (tbStampValFromRoots st.allocRootTags)) :=
    .shared (.ptr rfl (range (cm := cm) (backed good) _)) .nil
  let ⟨u,ts,go,keep,frame,params'⟩ := Params.retag top params 1
  change Params u [tokenRef] [key p] ts at params'
  cases params' with
  | plain bad _ => cases bad
  | @shared _ _ t _ _ _ live tail =>
    cases tail
    have same := keep.mem.trans (SharedBorrow.rooted_preserves cm).1
    refine ⟨u,t,?_,same,keep.caller.trans (SharedBorrow.rooted_preserves cm).2.1,frame,
      live,by rw [same]; exact good,bool_and_left ready.matching⟩
    change (if !validCallerMemory cm then Except.error FaultKind.unsupported
      else if !checkArgsMatchV2 vs sig then .error .unsupported
      else if !entryRefsValidTb {} m 1 sig vs [] || !ownedTreeOkWithVTablesV2 [] m sig vs then
        .error .undefined
      else if !spansPairwiseDisjoint (tbEntryValueSpans {} m 1 sig vs []) then
        .error .undefined
      else match miriBeginFrame (SharedBorrow.rooted cm).tbState 1 with
        | .err _ _ => .error .undefined
        | .ok tb =>
          let v := { st with tbState := tb }
          match tbRetagParamsLoop {} v (some 1) 1 sig vs
              (vs.map (tbStampValFromRoots v.allocRootTags)) [] with
          | .error f => .error f
          | .ok (z,ts) => .ok (root.atPc z 0 0 0 (slots p dead)
              (tbInitCallLocalTags 1 ts 0 body_0.locals))) = _
    have valid : validCallerMemory cm = true := h.1
    rw [valid,ready.matching,ready.refs,ready.owned,ready.disjoint,
      SharedBorrow.beginFrame (SharedBorrow.rooted_preserves cm).2.2]
    change (match tbRetagParamsLoop {} st (some 1) 1 sig vs
        (vs.map (tbStampValFromRoots st.allocRootTags)) [] with
      | .error f => Except.error f
      | .ok (z,ts) => .ok (root.atPc z 0 0 0 (slots p dead)
          (tbInitCallLocalTags 1 ts 0 body_0.locals))) = _
    rw [go]
    rfl

theorem prepare (ref : Ref s token (key p) tag) :
    ∃ u loan, Steps prog (initial s p tag) (calling u p tag loan) ∧ Stable s u ∧
      Ref u token (key p) loan := by
  have liveSlot : Steps prog (initial s p tag)
      (root.atPc s 0 0 1 (slots p unset) (tags tag .none)) := .one rfl
  have later : ∃ u loan, Steps prog (root.atPc s 0 0 1 (slots p unset) (tags tag .none))
      (calling u p tag loan) ∧ Stable s u ∧ Ref u token (key p) loan :=
    borrow (src := 1) (dst := 2) (ts' := tags tag) ref rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,loan,run,keep,key⟩ := later
  exact ⟨u,loan,liveSlot.thenDo run,keep,key⟩

end SizeQuery
