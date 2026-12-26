-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanSite

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.Redb.KeyOrder

namespace Witness

abbrev p : PtrVal := ⟨some 1,56,.isize⟩
abbrev tokenPtr : PtrVal := ⟨some 3,0,.isize⟩
abbrev q : PtrVal := ⟨some 4,0,.isize⟩
abbrev site (fixed : Bool) : Site := ⟨fixed,2,0,1,0,q,1⟩
abbrev width (fixed : Bool) := if fixed then some 8 else none
abbrev fmt (fixed : Bool) : Layout := ⟨4096,by decide,width fixed,width fixed⟩
abbrev eight (b : UInt8) : Bytes := b :: List.replicate 7 0
abbrev lane (b : UInt8) : List AllocByte := (eight b).map (fun x => .init x none)
abbrev optionBytes (fixed : Bool) :=
  if fixed then lane 1 ++ lane 8 else lane 0 ++ lane 0

/-- Two sorted entries. Removing the first leaves 170 bytes in the
variable-width case, exactly floor(512/3). -/
abbrev rows (fixed : Bool) : List Entry :=
  if fixed then [(eight 1,eight 3),(eight 2,eight 4)]
  else [([1],[3]),([2],List.replicate 157 4)]

abbrev bytes (fixed : Bool) : Bytes :=
  if fixed then [1,0,2,0] ++ eight 1 ++ eight 2 ++ eight 3 ++ eight 4
  else [1,0,2,0,21,0,0,0,22,0,0,0,23,0,0,0,180,0,0,0,1,2,3] ++ List.replicate 157 4

abbrev size (fixed : Bool) : UInt8 := if fixed then 36 else 180
abbrev len (fixed : Bool) : UInt64 := if fixed then 36 else 180

abbrev page (fixed : Bool) : Allocation :=
  ⟨1,3,.shared,optionBytes fixed ++ optionBytes fixed ++ [.init 56 (some 1)] ++
    List.replicate 7 (.init 0 (some 1)) ++ lane (size fixed) ++ lane 2 ++
    (bytes fixed).map (fun b => .init b none),true⟩
abbrev owner : Allocation :=
  ⟨2,3,.shared,lane 0 ++ List.replicate 8 (.init 0 (some 3)) ++ lane 0 ++ lane 0,true⟩
abbrev contents := List.replicate 24 (AllocByte.init 0 none)
abbrev allocator : Allocation := ⟨3,3,.shared,contents,true⟩
abbrev index : Allocation := ⟨4,3,.shared,lane 0,true⟩
abbrev caller (fixed : Bool) : CallerMemory := ⟨[page fixed,owner,allocator,index]⟩
noncomputable abbrev memory (fixed : Bool) := entryMemoryWithCaller (caller fixed)

theorem store (fixed : Bool) : (site fixed).Store (caller fixed) tokenPtr := by
  have base : SharedBorrow.InMemory (memory fixed) 2 0 32 3 owner :=
    ⟨rfl,rfl,by decide,rfl⟩
  exact ⟨Nat.ne_of_lt (show 1 < 2 by decide),⟨rfl,by decide,owner,base,by decide,rfl,rfl⟩,
    .inr ⟨3,allocator,rfl,rfl,rfl,by decide⟩,⟨3,allocator,contents,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem valid (fixed : Bool) :
    ValidEntryArgsTb (site fixed).method ((site fixed).request (caller fixed)) := by
  cases fixed <;> refine ⟨?_,rfl,?_,fun _ => ?_,?_⟩ <;> decide +kernel

end Witness
end Removals.Plan
