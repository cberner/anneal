-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchResult
public import BranchMakeExact
public import Anneal.Redb.LookupPath

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.KeyOrder
open Entry

/-- Every component of the page-number tuple lies in its declared
field width, so erasing the runtime scalar wrapper preserves its code. -/
theorem read_number {v : Val} {p : PageNo} (shape : represents p v) (index : Nat) :
    LookupPath.pageValue (answer index v) = some p := by
  let ⟨r,i,o,region,order,key,code,eq⟩ := shape
  rw [eq,code]
  have j : i < 1048576 := Nat.lt_of_lt_of_le key (Nat.succ_le_succ (Nat.div_le_self _ _))
  change some ((BitVec.ofNat 128 o).toNat * 576460752303423488 +
    (BitVec.ofNat 128 r).toNat * 1048576 + (BitVec.ofNat 128 i).toNat) = _
  rw [bv_toNat_ofNat_of_lt (Nat.lt_trans order (by decide)),
    bv_toNat_ofNat_of_lt (Nat.lt_trans region (by decide)),
    bv_toNat_ofNat_of_lt (Nat.lt_trans j (by decide))]

/-- A page-service snapshot includes the accessor, its matching PageImpl
with its real Arc, and the query. None of the premises mentions execution. -/
def Admitted (fixed : Bool) (fmt : Layout) (q : Bytes) (p : PageNo) (raw : Bytes)
    (input : Query) (x : Invocation) : Prop :=
  input = x.input ∧ raw = x.raw ∧ fmt = x.fmt ∧ q = x.query ∧ p = pageNumber x.d.pageCode ∧
    ValidEntryArgsTb (entryBody fixed) x.input ∧ WidthOk fixed x.query x.ks ∧
    Image (entryMemoryWithCaller x.cm) x.d x.fmt.keyWidth x.ks.length x.raw ∧
    PlainSlice (entryMemoryWithCaller x.cm) (x.q,x.l) x.query ∧
    checkValV2 (.slicePtr x.q x.l) slice = true ∧
    decodePage x.fmt x.raw = some (.branch x.ps x.ks)

noncomputable def newMethod : LookupPath.Method where
  program := Constructor.prog
  metadata := tbProgramMeta
  accepts := fun _ _ input => ValidEntryArgsTb body_9 input

noncomputable def branchMethod (fixed : Bool) (fmt : Layout) (q : Bytes) :
    LookupPath.BranchMethod where
  search := {
    program := entryProgram fixed
    metadata := tbProgramMeta
    accepts := fun p raw input => ∃ x, Admitted fixed fmt q p raw input x
  }
  loads := fun p raw input read => ∃ x v, Admitted fixed fmt q p raw input x ∧
    x.stored v ∧ read = ⟨newMethod,x.construct,v⟩

private theorem loaded {fixed : Bool} {fmt : Layout} {q : Bytes} {p : PageNo}
    {raw : Bytes} {input : Query} (read : LookupPath.Load)
    (h : (branchMethod fixed fmt q).loads p raw input read) :
    LookupPath.Exact read.method read.input read.value := by
  let ⟨x,v,ok,stored,eq⟩ := h
  let ⟨_,_,_,_,_,valid,_,image,_,_,parsed⟩ := ok
  let ⟨_,where_,result⟩ := x.constructed (fixed := fixed) valid image parsed
  let ⟨a,mem,decode⟩ := stored
  let ⟨b,base,same⟩ := where_
  cases Option.some.inj (mem.find.symm.trans base.find)
  cases decode.symm.trans same
  rw [eq]
  exact result

theorem branch_proof (fixed : Bool) (fmt : Layout) (q : Bytes) :
    LookupPath.BranchProof fmt (orderFor fixed) q (branchMethod fixed fmt q) := by
  intro p raw input ps ks accepted decoded _ sorted
  let ⟨x,ok⟩ := accepted
  let ⟨inp,data,format,query,_,valid,width,image,plain,check,parse⟩ := ok
  refine ⟨⟨_,x,_,ok,image.decode,rfl⟩,fun read => loaded read,?_⟩
  subst input raw fmt q
  cases Option.some.inj (parse.symm.trans decoded)
  let ⟨v,child,run,_,route,shape⟩ := child_for_key_exact fixed x valid
    ⟨image,plain,check,parse,sorted⟩ width
  exact ⟨_,child,run,read_number shape _,route⟩

end Branch
