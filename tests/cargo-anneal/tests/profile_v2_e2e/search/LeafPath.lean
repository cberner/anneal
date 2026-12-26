-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import NumberResult
public import LeafMakeExact

@[expose] public section

namespace Search
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured Caller

noncomputable abbrev orderFor (fixed : Bool) := if fixed then unsigned64 else byteSlices

/-- The leaf accessor stores page bytes directly, with no PageNumber
field. The supplied snapshot identifies this leaf by its stored bytes. -/
def Admitted (fixed : Bool) (fmt : Layout) (q raw : Bytes)
    (input : Query) (x : Invocation) : Prop :=
    input = x.input ∧ raw = x.raw ∧
    fmt = x.fmt ∧ q = x.query ∧
    ValidEntryArgsTb (if fixed then body_13 else body_12) x.input ∧
    (fixed = true → U64.Words x) ∧
    Image (entryMemoryWithCaller x.cm) x.aid x.off x.fmt x.raw (keys x.rows).length x.p x.len ∧
    PlainSlice (entryMemoryWithCaller x.cm) (x.q,x.l) x.query ∧
    decodePage x.fmt x.raw = some (.leaf x.rows)

noncomputable def findMethod (fixed : Bool) (fmt : Layout) (q : Bytes) :
    LookupPath.Method where
  program := entryProgForBody program (if fixed then 13 else 12)
  metadata := tbProgramMeta
  accepts := fun _ raw input => ∃ x, Admitted fixed fmt q raw input x

noncomputable def newMethod : LookupPath.Method where
  program := Insert.prog
  metadata := tbProgramMeta
  accepts := fun _ _ input => ValidEntryArgsTb leafConstructorBody input

noncomputable def leafMethod (fixed : Bool) (fmt : Layout) (q : Bytes) :
    LookupPath.LeafMethod where
  search := findMethod fixed fmt q
  loads := fun _ raw input read => ∃ x v, Admitted fixed fmt q raw input x ∧
    x.stored v ∧ read = ⟨newMethod,x.construct,v⟩
  extract := Removals.ValueRange.Extract
  observed := Removals.ValueRange.observed

private theorem loaded {fixed : Bool} {fmt : Layout} {q : Bytes} {p : PageNo}
    {raw : Bytes} {input : Query} {xs : List Entry}
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (read : LookupPath.Load) (h : (leafMethod fixed fmt q).loads p raw input read) :
    LookupPath.Exact read.method read.input read.value := by
  let ⟨x,v,ok,stored,eq⟩ := h
  let ⟨_,data,format,_,valid,_,image,_,parse⟩ := ok
  subst raw fmt
  cases Option.some.inj (parse.symm.trans decoded)
  let ⟨_,where_,result⟩ := x.constructed valid.1 image parse fits
  let ⟨a,mem,decode⟩ := stored
  let ⟨b,base,same⟩ := where_
  cases Option.some.inj (mem.find.symm.trans base.find)
  cases decode.symm.trans same
  rw [eq]
  exact result

theorem leaf_proof (fixed : Bool) (fmt : Layout) (q : Bytes) :
    LookupPath.LeafProof fmt (orderFor fixed) q (leafMethod fixed fmt q) := by
  intro p raw input xs accepted decoded fits sorted
  let ⟨x,ok⟩ := accepted
  let ⟨inp,data,format,query,valid,width,image,plain,parse⟩ := ok
  refine ⟨⟨_,x,_,ok,image.decode,rfl⟩,fun read => loaded decoded fits read,?_⟩
  subst input raw fmt q
  cases Option.some.inj (parse.symm.trans decoded)
  cases fixed with
  | false =>
    let ⟨i,run,_,result⟩ := find_bytes_exact x valid ⟨image,plain,parse,sorted⟩
    exact ⟨_,run,Removals.ValueRange.extract (x := x) valid.1 image parse fits result⟩
  | true =>
    let ⟨i,run,_,result⟩ := find_u64_exact x valid ⟨image,plain,parse,sorted⟩ (width rfl)
    exact ⟨_,run,Removals.ValueRange.extract (x := x) valid.1 image parse fits result⟩

end Search
