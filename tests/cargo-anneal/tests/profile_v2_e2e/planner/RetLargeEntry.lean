-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetLargePage
public import LeafEntry

@[expose] public section

namespace Removals.Large

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (View pageTag)
open Search.Caller (Image)

noncomputable abbrev largeProgram := entryProgForBody program singleLargeId

abbrev receiver (aid : Nat) (off : UInt64) (sz : Nat) (t : TbTagVal) : Guard :=
  ⟨⟨Search.Caller.root,argument aid off,t⟩,sz⟩

abbrev values (aid : Nat) (off : UInt64) (sz : Nat) :=
  [argument aid off,usize sz]

abbrev input (cm : CallerMemory) (aid : Nat) (off : UInt64) (sz : Nat) : Query :=
  ⟨values aid off sz,cm⟩

abbrev types := [accessor,unsigned]

noncomputable abbrev seeded (cm : CallerMemory) (aid : Nat) (off : UInt64) (sz : Nat) :=
  tbSeedEntryMemTags (SharedBorrow.rooted cm).allocRootTags (entryMemoryWithCaller cm)
    types (values aid off sz) [] []

noncomputable abbrev opened (cm : CallerMemory) (aid : Nat) (off : UInt64) (sz : Nat) :=
  Search.Caller.start cm (seeded cm aid off sz)

variable {cm : CallerMemory} {aid : Nat} {off : UInt64} {sz : Nat}
  {fmt : Layout} {raw : Bytes} {n : Nat} {p : PtrVal} {len : UInt64}

private theorem view (image : Image (entryMemoryWithCaller cm) aid off fmt raw n p len) :
    let s := opened cm aid off sz
    View s (.slicePtr p len) (pageTag s aid off) raw := by
  -- Neither a scalar argument nor an empty slice contributes a pointer
  -- tag in memory. In both calls only the receiver has nested pointers.
  let unused : PtrVal := ⟨none,0,.isize⟩
  have eq : seeded cm aid off sz = Search.Caller.seeded cm .indices aid off unused 0 := by
    let roots := (SharedBorrow.rooted cm).allocRootTags
    let m := entryMemoryWithCaller cm
    have same : ∀ fuel, tbSeedEntryMemTagsList [] roots m fuel (values aid off sz) types [] =
        tbSeedEntryMemTagsList [] roots m fuel (Search.Caller.args aid off unused 0)
          (Search.Caller.Kind.indices.types) [] := by
      intro fuel
      cases fuel <;> rfl
    exact same _
  unfold opened
  rw [eq]
  exact image.view .indices unused 0

structure Started (cm : CallerMemory) (aid : Nat) (off : UInt64) (p : PtrVal) (len : UInt64)
    (raw : Bytes) (s : StateTb) (t : TbTagVal) : Prop where
  mem : s.mem = entryMemoryWithCaller cm
  caller : s.callerMem = cm
  top : Top s 1 []
  live : Shared s accessorStruct (argument aid off) t
  page : View s (.slicePtr p len) (pageTag s aid off) raw

private theorem retag (image : Image (entryMemoryWithCaller cm) aid off fmt raw n p len) :
    let st := opened cm aid off sz
    let vs := values aid off sz
    ∃ s t, tbRetagParamsLoop {} st (some 1) 1 types vs
        (vs.map (tbStampValFromRoots st.allocRootTags)) [] = .ok (s,[t,.none]) ∧
      Started cm aid off p len raw s t := by
  let st := opened cm aid off sz
  let tags := seeded cm aid off sz
  let ⟨a,count⟩ := image.count
  have base : Search.Caller.Resident (entryMemoryWithCaller cm) ⟨some aid,off,.isize⟩ 56 :=
    .inr ⟨aid,a,rfl,count.baseOk.find,count.baseOk.live,count.baseOk.bound⟩
  have top : Top st 1 [] := ⟨[],rfl,Nat.lt_succ_self 1,ReadTree.Every.nil,ReadTree.Every.nil⟩
  let vs := values aid off sz
  have params : Params st types vs (vs.map (tbStampValFromRoots st.allocRootTags)) :=
    .shared (.ptr rfl (Search.Caller.range base tags)) (.plain rfl .nil)
  let ⟨u,ts,go,keep,frame,ready⟩ := Params.retag top params 1
  have page := (view (sz := sz) image).keep keep
  unfold pageTag at page
  rw [← keep.stored] at page
  let ⟨mem,caller,_⟩ := SharedBorrow.rooted_preserves cm
  change Params u [accessor,unsigned] [argument aid off,usize sz] ts at ready
  cases ready with
  | plain bad _ => cases bad
  | shared self tail =>
    cases tail with
    | plain _ done =>
      cases done
      exact ⟨u,_,go,keep.mem.trans mem,keep.caller.trans caller,frame,self,page⟩

private noncomputable def startCall (cm : CallerMemory) (aid : Nat) (off : UInt64)
    (sz : Nat) : Except FaultKind StateTb :=
  let vs := values aid off sz
  let m := entryMemoryWithCaller cm
  if !validCallerMemory cm then .error .unsupported
  else if !checkArgsMatchV2 vs types then .error .unsupported
  else if !entryRefsValidTb {} m 1 types vs [] || !ownedTreeOkWithVTablesV2 [] m types vs then
    .error .undefined
  else if !spansPairwiseDisjoint (tbEntryValueSpans {} m 1 types vs []) then
    .error .undefined
  else match miriBeginFrame (SharedBorrow.rooted cm).tbState 1 with
    | .err _ _ => .error .undefined
    | .ok tb =>
      let st := { opened cm aid off sz with tbState := tb }
      match tbRetagParamsLoop {} st (some 1) 1 types vs
          (vs.map (tbStampValFromRoots st.allocRootTags)) [] with
      | .error f => .error f
      | .ok (s,ts) => .ok (Search.Caller.atInput singleLargeId singleLargeBody vs s ts)

theorem enter (valid : ValidEntryArgsTb singleLargeBody (input cm aid off sz))
    (image : Image (entryMemoryWithCaller cm) aid off fmt raw n p len) :
    ∃ s t, initStateTbWith largeProgram tbProgramMeta (input cm aid off sz) =
      .ok ((receiver aid off sz t).initial s) ∧ Started cm aid off p len raw s t := by
  let ⟨caller,matchArgs,refs,disjoint,owned⟩ := valid
  let m := entryMemoryWithCaller cm
  let vs := values aid off sz
  have safe : spansPairwiseDisjoint (tbEntryValueSpans {} m 1 types vs []) = true :=
    disjoint rfl
  have heap : ownedTreeOkWithVTablesV2 [] m types vs = true := owned
  let ⟨s,t,tags,ready⟩ := retag (sz := sz) image
  refine ⟨s,t,?_,ready⟩
  have begin := SharedBorrow.beginFrame (st := (SharedBorrow.rooted cm).tbState)
    (SharedBorrow.rooted_preserves cm).2.2
  change startCall cm aid off sz = _
  unfold startCall
  dsimp only
  change validCallerMemory cm = true at caller
  change checkArgsMatchV2 vs types = true at matchArgs
  change entryRefsValidTb {} m 1 types vs [] = true at refs
  rw [caller,matchArgs,refs,heap,safe,begin]
  change (match tbRetagParamsLoop {} (opened cm aid off sz) (some 1) 1 types vs
      (vs.map (tbStampValFromRoots (opened cm aid off sz).allocRootTags)) [] with
    | .error f => Except.error f
    | .ok (u,ts) => .ok (Search.Caller.atInput singleLargeId singleLargeBody vs u ts)) = _
  rw [tags]
  rfl

end Removals.Large
