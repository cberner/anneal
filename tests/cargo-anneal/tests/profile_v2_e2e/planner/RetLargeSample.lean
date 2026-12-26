-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetLargeResult

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

namespace Large.Example
open Anneal.Redb.KeyOrder

-- One variable-width row fills 14 bytes, leaving two bytes unused.
abbrev bytes : Bytes := [1,0,1,0, 13,0,0,0, 14,0,0,0, 1,7,0,0]
abbrev rows : List Entry := [([1],[7])]
abbrev fmt : Layout := ⟨4096,by decide,none,none⟩
abbrev p : PtrVal := ⟨some 1,56,.isize⟩

abbrev lane (x : UInt8) : List AllocByte := [.init x none] ++ List.replicate 7 (.init 0 none)
abbrev allocation : Allocation :=
  ⟨1,3,.shared,List.replicate 32 (.init 0 none) ++ [.init 56 (some 1)] ++
    List.replicate 7 (.init 0 (some 1)) ++ lane 16 ++ lane 1 ++
    bytes.map (fun b => .init b none),true⟩
abbrev caller : CallerMemory := ⟨[allocation]⟩

private noncomputable abbrev memory := entryMemoryWithCaller caller

private theorem same {id : Nat} {a : Allocation} (alloc : p.allocId = some id)
    (find : findAllocation id memory.allocations = some a) : a = allocation := by
  change some 1 = some id at alloc
  cases alloc
  exact (Option.some.inj (show some allocation = some a from find)).symm

private theorem image : Search.Caller.Image memory 1 0 fmt bytes rows.length p 16 := by
  have base : SharedBorrow.InMemory memory 1 0 56 3 allocation :=
    ⟨rfl,rfl,by decide,rfl⟩
  have small : allocation.bytes.length < Nat.pow 2 64 := by decide
  have raw : PlainSlice memory (p,16) bytes := by
    refine ⟨rfl,rfl,?_⟩
    intro id a eq find
    rw [same eq find]
    rfl
  refine ⟨⟨rfl,?_,allocation,base,small,rfl,rfl⟩,
    ⟨rfl,?_,allocation,base,small,rfl,rfl⟩,⟨rfl,?_,allocation,base,small,rfl,rfl⟩,
    ⟨allocation,base,small,rfl,rfl⟩,?_,?_,raw,rfl,?_⟩
  · decide
  · decide
  · decide
  · intro w h
    cases h
  · decide
  · intro id a eq find
    rw [same eq find]
    exact small

private theorem leaf : LeafFits fmt bytes rows :=
  ⟨by decide,by decide,fun _ _ => ⟨True.intro,True.intro⟩,by decide⟩

def Returns (sz : Nat) (result : Bool) :=
  ∀ out, BehaviorTbWith largeProgram tbProgramMeta (input caller 1 0 sz) out ↔
    out = .returned ⟨.bool result,caller⟩

/-- A threshold exactly at the occupied length is met. Raising it
by one rejects the same page despite its unused capacity. -/
theorem boundary : Returns 14 true ∧ Returns 15 false := by
  have first : ValidEntryArgsTb singleLargeBody (input caller 1 0 14) :=
    ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩
  have second : ValidEntryArgsTb singleLargeBody (input caller 1 0 15) :=
    ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩
  exact ⟨(is_single_large_value_exact first image rfl leaf (by decide) (by decide)).2.2,
    (is_single_large_value_exact second image rfl leaf (by decide) (by decide)).2.2⟩

end Large.Example
end Removals
