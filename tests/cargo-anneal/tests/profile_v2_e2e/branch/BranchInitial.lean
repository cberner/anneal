-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchRoots

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.KeyOrder

namespace Entry

variable {s : StateTb} {d : Placement} {cm : CallerMemory} {w : Option Nat}
  {n : Nat} {raw query : Bytes} {q : PtrVal} {l : UInt64}

theorem loans (h : Image (entryMemoryWithCaller cm) d w n raw) (q : PtrVal) (l : UInt64) :
    Loans (opened cm d q l) d := by
  let ⟨pg,base,_⟩ := h.object
  let ⟨_,find,alive,_⟩ := h.backing
  let tags := seeded cm d q l
  let st := opened cm d q l
  let ⟨r,firstArg,page⟩ := Caller.root_tag (cm := cm) base.find base.live tags
  let ⟨k,secondArg,inner⟩ := Caller.root_tag (cm := cm) find alive tags
  have seed : st.memTags = nested d r k := seeded_exact h firstArg secondArg q l
  have ac : tbLookupMemTag d.aid (d.off.toNat+16) st.memTags = some r := by
    rw [seed]
    dsimp only [nested,tbLookupMemTag]
    rw [slot_fresh h.separate,nat_beq_refl,nat_beq_refl]
    rfl
  have source : tbLookupMemTag d.pid d.pos.toNat st.memTags = some k := by
    rw [seed]
    dsimp only [nested,tbLookupMemTag]
    rw [nat_beq_refl,nat_beq_refl]
    rfl
  refine ⟨?_,k,source,inner⟩
  have mem : st.mem = entryMemoryWithCaller cm := (SharedBorrow.rooted_preserves cm).1
  have range : Range st (address d.pid d.pos) (storedTag st d.aid d.off) 32 := by
    refine .backed rfl ?_ page ?_ base.bound
    · unfold storedTag
      rw [ac]
      rfl
    · rw [mem]
      exact base.find
  exact .ptr rfl range

abbrev actual (d : Placement) (q : PtrVal) (l : UInt64) (t r : TbTagVal) : Args :=
  ⟨d.accessor,t,.slicePtr q l,r⟩

abbrev source (fixed : Bool) (a : Args) : Frame :=
  ⟨if fixed then 2 else 1,fixed,Caller.root,a⟩

private theorem pair {ts : List TbTagVal} (h : Params s types (args d q l) ts) :
    ∃ t r, ts = [t,r] ∧ Shared s ty_4 d.accessor t ∧ Shared s bytes (.slicePtr q l) r := by
  cases h with
  | plain bad _ => cases bad
  | shared self rest =>
    cases rest with
    | plain bad _ => cases bad
    | shared second tail =>
      cases tail
      exact ⟨_,_,rfl,self,second⟩

theorem retag (fixed : Bool) (valid : validCallerMemory cm = true)
    (h : Image (entryMemoryWithCaller cm) d w n raw)
    (input : PlainSlice (entryMemoryWithCaller cm) (q,l) query)
    (check : checkValV2 (.slicePtr q l) slice = true) :
    let st := opened cm d q l
    let vs := args d q l
    ∃ u t r, tbRetagParamsLoop {} st (some 1) 1 types vs
        (vs.map (tbStampValFromRoots st.allocRootTags)) [] = .ok (u,[t,r]) ∧
      Ready u (source fixed (actual d q l t r)) d w n raw query ∧
      Top u 1 [] ∧ u.callerMem = cm := by
  let st := opened cm d q l
  let tags := seeded cm d q l
  let ⟨a,base,_⟩ := h.count.backing
  have first : Caller.Resident (entryMemoryWithCaller cm) (address d.aid d.off) 32 :=
    .inr ⟨d.aid,a,rfl,base.find,base.live,base.bound⟩
  have top : Top st 1 [] := ⟨[],rfl,Nat.lt_succ_self 1,ReadTree.Every.nil,ReadTree.Every.nil⟩
  let vs := args d q l
  have params : Params st types vs (vs.map (tbStampValFromRoots st.allocRootTags)) :=
    .shared (.ptr rfl (Caller.range first tags))
      (.shared (Caller.reference (n := l) (lay := ⟨1,0⟩) rfl (Caller.resident_byte input) tags) .nil)
  let ⟨u,ts,go,keep,frame,ready⟩ := Params.retag top params 1
  let ⟨t,r,eq,self,left⟩ := pair (d := d) ready
  rw [eq] at go
  let ⟨mem,caller,_⟩ := SharedBorrow.rooted_preserves cm
  have initial : st.mem = entryMemoryWithCaller cm := mem
  have before : Image st.mem d w n raw := by rw [initial]; exact h
  have backing := (loans h q l).grow before (Grows.ofPreserve keep)
  have same := keep.mem.trans initial
  have original := keep.caller.trans (show st.callerMem = cm from caller)
  have view : View u (.slicePtr q l) r query :=
    ⟨⟨q,l,rfl,by rw [same]; exact input⟩,left,check⟩
  refine ⟨u,t,r,go,⟨before.grow (Grows.ofPreserve keep),backing,rfl,self,view,
    .start frame ?_,frame.below⟩,frame,original⟩
  rw [same,original]
  exact Anneal.MirSymExec.V2.ProgramExec.restored_entry valid

end Entry
end Branch
