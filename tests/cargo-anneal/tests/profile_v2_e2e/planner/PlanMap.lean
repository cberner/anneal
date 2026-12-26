-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanEdit
public import Anneal.Redb.LeafUpdate

@[expose] public section

namespace Removals.Plan.Site

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.Redb Anneal.Redb.Mutation

/-- At or above the merge threshold, a dirty nonempty leaf takes the
Rebuild disposition. When the caller permits the in-place optimization
and the guard performs its local write, the new tree agrees with the
finite-map deletion, including the value returned by the old lookup.

The facts about the planner concern the captured Rust entry point.
Reachability of the old page after the upward path and the guard's
final write are separate obligations of the mutator. -/
theorem in_place_update (a : Site)
    {cm : CallerMemory} {fmt : Layout} {ptr p : PtrVal} {len : UInt64}
    {raw : Bytes} {left right : List Entry} {e : Entry}
    (valid : ValidEntryArgsTb a.method (a.request cm))
    (st : Store a cm ptr)
    (pg : Pages a cm fmt raw (left ++ e :: right) [left.length] p len)
    (key : fmt.keyWidth = a.width) (val : fmt.valueWidth = a.width)
    (hp : fmt.pageSize < Retained.limit) (fits : LeafFits fmt raw (left ++ e :: right))
    (small : raw.length < Retained.limit)
    {ord s oldRoot n xs t root h pages page query}
    (before : Counted fmt ord s oldRoot n xs)
    (row : Row fmt (decodePage fmt) ord t h [root] [] pages xs)
    (unique : UniquePages pages) (member : page ∈ pages) (live : t page = some raw)
    (hit : equivalent ord query e.1 = true) (remain : left ++ right ≠ [])
    (large : Nat.div fmt.pageSize 3 ≤
      leafBytes fmt (left ++ right).length (payloadBytes (left ++ right))) :
    let q := a.request cm
    let assumptions := contracts fmt.pageSize
    WellFormedWithQueriesTb assumptions a.prog q ∧
      ¬ DivergesWithQueriesTb assumptions a.prog q ∧
      ReachesQueryResultTb assumptions a.prog q
        (.done (.returned ⟨result (left ++ right).length 2,cm⟩)) ∧
      nextLength n (some e) none = some (n - 1) ∧
      ∀ u dst, Written t u page dst → decodePage fmt dst = some (.leaf (left ++ right)) →
        ∃ ys, ∃ after : Counted fmt ord u (some root) (n - 1) ys,
          Update (contents before.tree) (contents after.tree) query none (some e.2) := by
  let ⟨wf,term,ready,defer⟩ := a.dirty_leaf valid st pg key val hp fits small before
    row unique member live
  have run := ready.mpr ((deferred_iff _ _ _ _).mpr
    ⟨remain,Nat.not_lt_of_ge large,rfl,rfl⟩)
  let ⟨_,count,pending,_⟩ := defer run
  refine ⟨wf,term,run,count,?_⟩
  intro u dst write read
  let ⟨_,ys,after,update⟩ := pending.map_on_drop hit write read
  exact ⟨ys,after,update⟩

end Removals.Plan.Site
