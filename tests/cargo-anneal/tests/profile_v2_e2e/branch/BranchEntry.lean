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
public import BranchInitial

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.KeyOrder

namespace Entry

variable {s : StateTb} {d : Placement} {cm : CallerMemory} {w : Option Nat}
  {n : Nat} {raw query : Bytes} {q : PtrVal} {l : UInt64}


abbrev entryId (fixed : Bool) := if fixed then 2 else 1
noncomputable abbrev entryBody (fixed : Bool) := if fixed then body_2 else body_1
noncomputable abbrev entryProgram (fixed : Bool) :=
  entryProgForBody program (entryId fixed)

theorem method (fixed : Bool) (cm : CallerMemory) (d : Placement) (q : PtrVal) (l : UInt64) :
    initStateTbWith (entryProgram fixed) tbProgramMeta ⟨args d q l,cm⟩ =
      Caller.launch (entryId fixed) (entryBody fixed) cm types (args d q l) (seeded cm d q l) := by
  cases fixed <;> rfl

theorem enter (fixed : Bool)
    (valid : ValidEntryArgsTb (entryBody fixed) ⟨args d q l,cm⟩)
    (h : Image (entryMemoryWithCaller cm) d w n raw)
    (input : PlainSlice (entryMemoryWithCaller cm) (q,l) query)
    (check : checkValV2 (.slicePtr q l) slice = true) :
    ∃ s t r, initStateTbWith (entryProgram fixed) tbProgramMeta ⟨args d q l,cm⟩ =
        .ok ((source fixed (actual d q l t r)).positionBegin s) ∧
      Ready s (source fixed (actual d q l t r)) d w n raw query ∧
      Top s 1 [] ∧ s.callerMem = cm := by
  have signature : ((entryBody fixed).locals.drop 1).take
      (entryBody fixed).argumentCount = types := by cases fixed <;> rfl
  have metadata : (entryBody fixed).tbMeta = {} := by cases fixed <;> rfl
  have tables : (entryBody fixed).vtables = [] := by cases fixed <;> rfl
  unfold ValidEntryArgsTb ValidEntryArgsTbWith at valid
  rw [signature,metadata,tables] at valid
  let ⟨caller,matchArgs,refs,disjoint,owned⟩ := valid
  let m := entryMemoryWithCaller cm
  let vs := args d q l
  change entryRefsValidTb {} m 1 types vs [] = true at refs
  have safe : spansPairwiseDisjoint (tbEntryValueSpans {} m 1 types vs []) = true :=
    disjoint rfl
  have heap : ownedTreeOkWithVTablesV2 [] m types vs = true := owned
  let ⟨s,t,r,go,ready,top,original⟩ := retag fixed caller h input check
  refine ⟨s,t,r,?_,ready,top,original⟩
  rw [method,Caller.launch_ok caller matchArgs refs heap safe go]
  cases fixed <;> rfl

end Entry
end Branch
