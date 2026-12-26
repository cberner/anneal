-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetResult

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

namespace Example
open Anneal.Redb.KeyOrder

-- Three rows with variable widths. The middle value occupies no bytes.
-- Two deletion indices alias the unused tail of the same allocation.
abbrev bytes : Bytes :=
  [1,0,3,0, 29,0,0,0, 30,0,0,0, 31,0,0,0, 32,0,0,0, 32,0,0,0, 34,0,0,0,
   1,2,3,7,8,9] ++ List.replicate 14 0 ++ [2] ++ List.replicate 7 0
abbrev rows : List Entry := [([1],[7]),([2],[]),([3],[8,9])]
abbrev fmt : Layout := ⟨4096,by decide,none,none⟩
abbrev p : PtrVal := ⟨some 1,56,.isize⟩
abbrev q : PtrVal := ⟨some 1,96,.isize⟩
abbrev lane (x : UInt8) : List AllocByte := [.init x none] ++ List.replicate 7 (.init 0 none)
abbrev allocation : Allocation :=
  ⟨1,3,.shared,List.replicate 32 (.init 0 none) ++ [.init 56 (some 1)] ++
    List.replicate 7 (.init 0 (some 1)) ++ lane 56 ++ lane 3 ++
    bytes.map (fun b => .init b none),true⟩
abbrev caller : CallerMemory := ⟨[allocation]⟩
abbrev input := request caller 1 0 q 2
private noncomputable abbrev memory := entryMemoryWithCaller caller

private theorem same {id : Nat} {a : Allocation} (alloc : p.allocId = some id)
    (find : findAllocation id memory.allocations = some a) : a = allocation := by
  change some 1 = some id at alloc
  cases alloc
  exact (Option.some.inj (show some allocation = some a from find)).symm

private theorem image : Search.Caller.Image memory 1 0 fmt bytes rows.length p 56 := by
  have base : SharedBorrow.InMemory memory 1 0 56 3 allocation :=
    ⟨rfl,rfl,by decide,rfl⟩
  have small : allocation.bytes.length < Nat.pow 2 64 := by decide
  have raw : PlainSlice memory (p,56) bytes := by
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

private theorem indices : Buffer memory q 0 [0,2] := by
  refine .inr ⟨1,allocation,rfl,⟨rfl,rfl,by decide,rfl⟩,?_,rfl,rfl,rfl,rfl,True.intro⟩
  decide

private theorem ready : ValidEntryArgsTb retainBody input :=
  ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

private theorem leaf : LeafFits fmt bytes rows :=
  ⟨by decide,by decide,fun _ _ => ⟨True.intro,True.intro⟩,by decide⟩

/-- Both mutable callback reborrows execute, with two reads of each
column and the original caller memory on return. -/
theorem two_removals : Returns input [([2],[])] := by
  have ordered : Retained.ValidIndices rows.length 0 [0,2] :=
    ⟨by decide,by decide,by decide,by decide,True.intro⟩
  let ⟨kept,cut,_,answer,result⟩ := retained_after_removals_exact ready image rfl leaf
    (by decide) indices rfl ordered
  have counted : some (1,1) = some (kept.length,payloadBytes kept) := answer
  have left := congrArg Prod.fst (Option.some.inj counted)
  have right := congrArg Prod.snd (Option.some.inj counted)
  unfold Returns retainedPair at result
  change 1 = kept.length at left
  change 1 = payloadBytes kept at right
  rw [← left,← right] at result
  exact result
end Example

end Removals
