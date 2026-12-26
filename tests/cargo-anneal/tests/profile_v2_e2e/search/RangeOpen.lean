-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RangeFrame
public import LeafFrame

@[expose] public section

namespace Removals.ValueRange
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader
open Search (Fits)
open Removals.ValueEnd (flow flowTy flowValid tryWord)

open Search.Caller (Image Resident resident_byte root opened seeded atInput)
open Search (View pageTag)

abbrev types := [accessor,unsigned]
abbrev inputs (aid : Nat) (off : UInt64) (i : Nat) := [argument aid off,usize i]

/-- The accessor is unchanged between the two calls. A scalar index
carries no nested pointers, so it seeds exactly the same memory tags
as a query slice. -/
noncomputable abbrev initial (cm : CallerMemory) (aid : Nat) (off : UInt64)
    (p : PtrVal) (len : UInt64) := opened cm .query aid off p len

variable {cm : CallerMemory} {aid : Nat} {off : UInt64} {fmt : Layout} {raw : Bytes}
  {n i : Nat} {p : PtrVal} {len : UInt64}

structure Ready (s : StateTb) (cm : CallerMemory) (aid : Nat) (off : UInt64)
    (fmt : Layout) (raw : Bytes) (n : Nat) (t : TbTagVal) : Prop where
  mem : s.mem = entryMemoryWithCaller cm
  caller : s.callerMem = cm
  top : Top s 1 []
  live : Shared s accessorStruct (argument aid off) t
  page : Page s (argument aid off) fmt raw n

private theorem page_of_image {s : StateTb} (img : Image s.mem aid off fmt raw n p len)
    (view : View s (.slicePtr p len) (pageTag s aid off) raw) (pos : 0 < raw.length) :
    Page s (argument aid off) fmt raw n := by
  have live := resident_byte img.data
  rw [Nat.mul_one,img.data.size] at live
  cases live with
  | inl empty => exact False.elim (Nat.ne_of_gt pos empty.2)
  | inr present =>
    let ⟨id,a,eq,find,_⟩ := present
    exact ⟨img.header,aid,off,p,len,id,a,rfl,img.key,img.value,img.sliceField,view.ref,eq,find,
      img.data.size,img.data.contents id a eq find,img.limit id a eq find⟩

theorem prepare (img : Image (entryMemoryWithCaller cm) aid off fmt raw n p len)
    (pos : 0 < raw.length) (i : Nat) :
    let st := initial cm aid off p len
    let vs := inputs aid off i
    ∃ s t, tbRetagParamsLoop {} st (some 1) 1 types vs
        (vs.map (tbStampValFromRoots st.allocRootTags)) [] = .ok (s,[t,.none]) ∧
      Ready s cm aid off fmt raw n t := by
  let st := initial cm aid off p len
  let ⟨a,count⟩ := img.count
  have base : Resident (entryMemoryWithCaller cm) ⟨some aid,off,.isize⟩ 56 :=
    .inr ⟨aid,a,rfl,count.baseOk.find,count.baseOk.live,count.baseOk.bound⟩
  have top : Top st 1 [] :=
    ⟨[],rfl,Nat.lt_succ_self 1,ReadTree.Every.nil,ReadTree.Every.nil⟩
  let vs := inputs aid off i
  have params : Params st types vs (vs.map (tbStampValFromRoots st.allocRootTags)) :=
    .shared (.ptr rfl (Search.Caller.range base (seeded cm .query aid off p len)))
      (.plain rfl .nil)
  let ⟨u,ts,go,keep,frame,ready⟩ := Params.retag top params 1
  have view := (img.view .query p len).keep keep
  unfold pageTag at view
  rw [← keep.stored] at view
  let ⟨mem,caller,_⟩ := SharedBorrow.rooted_preserves cm
  have same := keep.mem.trans mem
  have image : Image u.mem aid off fmt raw n p len := by rw [same]; exact img
  have page := page_of_image image view pos
  change Params u [accessor,unsigned] [argument aid off,usize i] ts at ready
  cases ready with
  | plain bad _ => cases bad
  | shared self next =>
    cases next with
    | plain _ more =>
      cases more
      exact ⟨u,_,go,same,keep.caller.trans caller,frame,self,page⟩

end Removals.ValueRange
