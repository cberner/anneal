-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsSeed
public import InsReturn

@[expose] public section

namespace Insert.Entry

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (pageImplTy address)
open Search.Caller (Resident)

variable {cm : CallerMemory} {d : Input} {pg inner : Nat} {off len : UInt64}
    {raw : Bytes} {s : StateTb}

structure Started (cm : CallerMemory) (f : Inspect) (p : PtrVal)
    (len : UInt64) (raw : Bytes) (s : StateTb) : Prop where
  mem : s.mem = entryMemoryWithCaller cm
  caller : s.callerMem = cm
  top : Top s 1 []
  page : PageRef s f.d f.pt p len raw
  key : Ref s bytes f.d.k f.kt
  val : Ref s bytes f.d.v f.vt

private theorem optionParam (s : StateTb) (w : Option Nat) (roots : List (AllocId × Nat)) :
    tbReborrowVal s (some 1) .fnEntry true widthTy (optWidth w)
      (tbStampValFromRoots roots (optWidth w)) {} none [] [] = .ok (s,label w) := by
  cases w <;> rfl

theorem retag (image : Image (entryMemoryWithCaller cm) d pg inner off len raw)
    (k : Arg (entryMemoryWithCaller cm) d.key d.keyLen)
    (v : Arg (entryMemoryWithCaller cm) d.value d.valLen) :
    let st := opened cm d
    ∃ s pt kt vt, let f : Inspect := ⟨d,pt,kt,vt⟩
      tbRetagParamsLoop {} st (some 1) 1 Input.types d.args
        (d.args.map (tbStampValFromRoots st.allocRootTags)) [] = .ok (s,f.loans) ∧
      Started cm f (address inner off) len raw s := by
  let st := opened cm d
  let tags := seeded cm d
  let ⟨a,base,_⟩ := image.arc.backing
  have root : Resident (entryMemoryWithCaller cm) ⟨some d.pid,d.off,.isize⟩ 32 :=
    .inr ⟨d.pid,a,rfl,base.find,base.live,base.bound⟩
  have page : Shared st pageImplTy d.page (tbStampValFromRoots st.allocRootTags d.page) :=
    .ptr rfl (Caller.range root tags)
  have top : Top st 1 [] := ⟨[],rfl,Nat.lt_succ_self 1,ReadTree.Every.nil,ReadTree.Every.nil⟩
  let key := Caller.reference (n := d.keyLen) (elem := byte) (lay := ⟨1,0⟩) rfl k.resident tags
  let val := Caller.reference (n := d.valLen) (elem := byte) (lay := ⟨1,0⟩) rfl v.resident tags
  let ⟨x,pt,step,pres,p,live⟩ := page.enter top
  let ⟨y,kt,keyStep,keyPres,q,live'⟩ := (key.keep pres).enter live
  let first := pres.trans keyPres
  let ⟨s,vt,valStep,valPres,r,last⟩ := (val.keep first).enter live'
  let prior := first.trans valPres
  let all := (buffer image).keep prior
  let ⟨mem,caller,_⟩ := SharedBorrow.rooted_preserves cm
  have same : s.mem = entryMemoryWithCaller cm := prior.mem.trans mem
  have number : Number.Stored s.mem d.pid d.off pg := by rw [same]; exact image.number
  refine ⟨s,pt,kt,vt,?_,same,prior.caller.trans caller,last,
    ⟨all,⟨p.keep (keyPres.trans valPres),pageValid all number,rfl⟩,rfl⟩,
    ⟨q.keep valPres,by rw [same]; exact k.valid,k.check⟩,
    ⟨r,by rw [same]; exact v.valid,v.check⟩⟩
  let ts := st.allocRootTags
  exact takeParam step (takeParam rfl (takeParam (optionParam x d.fmt.keyWidth ts)
    (takeParam (optionParam x d.fmt.valueWidth ts) (takeParam keyStep (takeParam valStep rfl)))))

end Insert.Entry
