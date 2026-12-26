-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanEntry
public import PlanRun

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

namespace Site

/-- Match the captured iterator and fixed-width traits for both
instantiations. The service specifies one fixed page size for this
store, with no change to caller memory. -/
abbrev width (a : Site) := if a.fixed then some 8 else (none : Option Nat)

/-- Exact result of the real redb deletion planner, from initialization
through the root return. This includes the in-place iterator, its
mapped closure, both fixed-width queries, the read-only allocator
query, the checked sizing helper and the strict merge test.

Only the external page-size read is assumed. The allocator argument
is opaque, and all of the caller's allocations are preserved. -/
theorem plan_leaf_delete_exact (a : Site) {cm : CallerMemory} {fmt : Layout}
    {ptr p : PtrVal} {len : UInt64} {raw : Bytes} {xs : List Entry} {ids : List Nat}
    (valid : ValidEntryArgsTb a.method (a.request cm))
    (st : Store a cm ptr) (pg : Pages a cm fmt raw xs ids p len)
    (key : fmt.keyWidth = a.width) (val : fmt.valueWidth = a.width)
    (hp : fmt.pageSize < Retained.limit) (fits : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit)
    (ordered : Retained.ValidIndices xs.length 0 ids) :
    let assumptions := contracts fmt.pageSize
    let q := a.request cm
    WellFormedWithQueriesTb assumptions a.prog q ∧
      ¬ DivergesWithQueriesTb assumptions a.prog q ∧
      ∃ kept cut, Retained.Erases 0 xs ids kept cut ∧
        ∀ out, ReachesQueryResultTb assumptions a.prog q (.done out) ↔
          out = terminal fmt kept cm := by
  let ⟨s,x,y,z,tag,init,top,safe,caller,mem,pos,resident,service,leaf,slice,source,buffer⟩ :=
    begin st pg valid
  let f := a.frame x y z
  let ⟨kept,cut,edit,run⟩ := f.runDelete rfl key val hp top safe mem pos resident service
    leaf slice source pg.decoded fits small buffer pg.size ordered
  rw [caller] at run
  let ⟨wf,term,done,unique⟩ := run.complete (q := a.request cm) init
  exact ⟨wf,term,kept,cut,edit,fun out => ⟨unique out,fun eq => by rw [eq]; exact done⟩⟩

end Site
end Removals.Plan
