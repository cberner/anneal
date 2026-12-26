-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsEntry

@[expose] public section

namespace Insert.Example

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


-- A small model image of one variable-width pair with ten bytes to
-- spare. Both candidate slices point into the spare space, so the two
-- loans and the Arc payload have a common allocation.
abbrev raw : Bytes :=
  [1,0,1,0, 13,0,0,0, 14,0,0,0, 1,2, 3,4] ++ List.replicate 8 0
abbrev rows : List Anneal.Redb.Entry := [([1],[2])]
abbrev fmt : Layout := ⟨4096,by decide,none,none⟩
abbrev lane (x : UInt8) (a : Option Nat := none) : List AllocByte :=
  [.init x a] ++ List.replicate 7 (.init 0 a)
abbrev page : Allocation :=
  ⟨1,3,.shared,lane 0 (some 2) ++ lane 24 ++ lane 0 ++ lane 0,true⟩
abbrev data : Allocation :=
  ⟨2,3,.shared,lane 1 ++ lane 1 ++ raw.map (fun x => .init x none),true⟩
abbrev caller : CallerMemory := ⟨[page,data]⟩
abbrev input (long : Bool) : Input :=
  ⟨1,0,1,fmt,⟨some 2,30,.isize⟩,1,⟨some 2,31,.isize⟩,if long then 2 else 1⟩
noncomputable abbrev memory := entryMemoryWithCaller caller

theorem image (long : Bool) : Image memory (input long) 0 2 0 24 raw := by
  have base : SharedBorrow.InMemory memory 1 0 32 3 page := ⟨rfl,rfl,by decide,rfl⟩
  have small : page.bytes.length < Nat.pow 2 64 := by decide
  have plain : PlainSlice memory (advance (Branch.address 2 0) 16,24) raw := by
    refine ⟨rfl,rfl,?_⟩
    intro i a id find
    change some 2 = some i at id
    cases id
    have same := Option.some.inj (show some data = some a from find)
    rw [← same]
    rfl
  exact ⟨⟨rfl,by decide,page,base,small,rfl,rfl⟩,⟨by decide,page,base,small,rfl,rfl⟩,
    rfl,⟨data,rfl,rfl,by unfold Fits; decide,by decide⟩,plain,rfl⟩

theorem valid (long : Bool) : ValidEntryArgsTb body_2 ((input long).query caller) := by
  cases long <;> exact ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

end Insert.Example
