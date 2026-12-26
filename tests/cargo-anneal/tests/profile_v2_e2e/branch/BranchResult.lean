-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchRequest
public import BranchRoute

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.KeyOrder
open Entry

/-- Complete execution for either captured specialization of
`BranchAccessor::child_for_key`. The returned page is the one chosen
by ordered routing. Neither the search nor projected return memory
can fault, diverge, or expose any of the private stack slots. -/
theorem child_for_key_exact (fixed : Bool) (x : Invocation)
    (valid : ValidEntryArgsTb (entryBody fixed) x.input)
    (page : Represents x (orderFor fixed))
    (sizes : WidthOk fixed x.query x.ks) :
    let ord := orderFor fixed
    let i := (rank ord x.query x.ks).1
    ∃ v p, Caller.Returns (entryProgram fixed) x.input (answer i v) ∧
      childForKey ord x.query x.ps x.ks = some (i,p) ∧ route ord x.query x.ps x.ks = some p ∧
      represents p v := by
  let ⟨s,t,r,start,ready,top,caller⟩ := enter fixed valid page.image page.plain page.check
  let ⟨u,v,p,steps,progress,key,way,shape⟩ := child_for_key ready rfl page.decoded sizes page.sorted
  exact ⟨v,p,answer_returns fixed x _ start steps ready.safe top caller progress shape,
    key,way,shape⟩

end Branch
