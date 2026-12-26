-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetLargeBody
public import RetLargeMeasure
public import RetLargeEntry
public import RetEntry

@[expose] public section

namespace Removals.Large

local instance : UnitEntry := ⟨singleLargeId⟩

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader


open Anneal.MirSymExec.V2.ProgramExec (restored_entry)

/-- The real singleton test returns exactly the occupied-byte comparison
on singleton pages, and false on all others. Equality counts as large. -/
theorem is_single_large_value_exact {cm : CallerMemory} {aid : Nat} {off : UInt64}
    {p : PtrVal} {len : UInt64} {fmt : Layout} {raw : Bytes} {xs : List Entry} {sz : Nat}
    (valid : ValidEntryArgsTb singleLargeBody (input cm aid off sz))
    (image : Search.Caller.Image (entryMemoryWithCaller cm) aid off fmt raw xs.length p len)
    (decoded : decodePage fmt raw = some (.leaf xs))
    (fits : LeafFits fmt raw xs) (small : raw.length < Retained.limit)
    (threshold : sz < Retained.limit) :
    let q := input cm aid off sz
    WellFormedTbWith largeProgram tbProgramMeta q ∧
      ¬ DivergesTbWith largeProgram tbProgramMeta q ∧
      ∀ out, BehaviorTbWith largeProgram tbProgramMeta q out ↔
        out = .returned ⟨.bool (if xs.length = 1 then decide (sz ≤ occupied fmt xs)
          else false),cm⟩ := by
  let ⟨s,t,init,ready⟩ := enter valid image
  let g := receiver aid off sz t
  have src : Source s g.v fmt raw xs.length := by
    refine ⟨aid,off,p,len,rfl,?_,ready.page,?_⟩
    · rw [ready.mem]
      exact image
    · intro empty
      subst raw
      cases decoded
  let ⟨base,start,measure⟩ := measured decoded fits
  have reader : Reader false true fmt raw xs.length (Retained.valuePositions fmt raw xs.length base) :=
    (ValueEnd.readers fits small).value base start
  let ⟨z,steps,same⟩ := Guard.body (g := g) reader src.page ready.top.below
    (src.page.header.ref ready.live) threshold small measure fits.2.2.2
  let result := if xs.length = 1 then decide (sz ≤ occupied fmt xs) else false
  let slots := g.slots (live (.bool result)) dead dead dead dead dead dead
  let final := g.finished z result
  have exit : evalStepTbWithState selected tbProgramMeta 0 final =
      leave final (.bool result) slots := by rfl
  have frame : Stable s final := same.trans (overlay _ _)
  refine terminal init steps (frame.top ready.top) (frame.caller.trans ready.caller)
    ?_ (fun _ => rfl) exit
  rw [frame.caller,frame.mem,ready.caller,ready.mem]
  exact restored_entry valid.1

end Removals.Large
