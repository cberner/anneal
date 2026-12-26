-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanStart
public import PlanSeeding

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

open Anneal.MirSymExec.V2.ProgramExec (restored_entry)
open Search.U64 (Safe)

namespace Site

variable {a : Site} {cm : CallerMemory} {fmt : Layout} {raw : Bytes} {xs : List Entry}
    {ids : List Nat} {p ptr : PtrVal} {len : UInt64}

theorem begin (st : Store a cm ptr) (pg : Pages a cm fmt raw xs ids p len)
    (valid : ValidEntryArgsTb a.method (a.request cm)) :
    ∃ s x y z tag, let f := a.frame x y z
      initStateTbWith a.prog tbProgramMeta (a.request cm) = .ok (f.initial s) ∧
      Top s 1 [] ∧ Safe s ∧ s.callerMem = cm ∧ validCallerMemory (frameMemory s) = true ∧
      0 < s.mem.nextAllocId ∧ Located s.mem ptr ∧ Frame.Source f s ptr tag ∧
      Ref s accessorStruct f.leaf f.leafTag ∧ Ref s indicesTy f.indices f.indicesTag ∧
      Removals.Source s f.leaf fmt raw xs.length ∧ Buffer s.mem f.q 0 ids := by
  have h := checked valid
  let ⟨s,x,y,z,go,keep,top,helper,leaf,indices⟩ := retag st pg
  let ⟨tag,source,located⟩ := ready (y := y) (z := z) st pg keep helper
  let ⟨ref,slice,acc,buffer⟩ :=
    tailReady pg.image pg.decoded pg.buffer h.indices h.tail keep leaf indices (pageTag st pg)
  have mem : s.mem = entryMemoryWithCaller cm :=
    keep.mem.trans (SharedBorrow.rooted_preserves cm).1
  have caller : s.callerMem = cm :=
    keep.caller.trans (SharedBorrow.rooted_preserves cm).2.1
  have safe : Safe s := by
    refine .start top ?_
    rw [caller,mem]
    exact restored_entry h.caller
  refine ⟨s,x,y,z,tag,h.init go,top,safe,caller,?_,?_,located,source,ref,slice,acc,buffer⟩
  · unfold frameMemory
    rw [mem]
    exact h.caller
  · let ⟨_,b,_,_,find,_⟩ := located
    exact Nat.lt_of_le_of_lt (Nat.zero_le b.allocId)
      (safe.fresh b (findAllocation_mem find))

end Site
end Removals.Plan
