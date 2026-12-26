-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetStates

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold


/-- Both concrete planner instantiations. The two MIR bodies have the
same locals and blocks except for the receiver and fixed-width calls. -/
structure Frame where
  fixed : Bool
  k : Link
  helper : PtrVal
  p : PtrVal
  q : PtrVal
  len : UInt64
  helperTag : TbTagVal
  leafTag : TbTagVal
  indicesTag : TbTagVal

namespace Frame

abbrev id (f : Frame) := if f.fixed then 2 else 1
abbrev method (f : Frame) := if f.fixed then body_2 else body_1
abbrev receiverTy (f : Frame) := if f.fixed then ty_17 else ty_9
abbrev prog (f : Frame) := { program with entryDefId := f.id }
abbrev handle (f : Frame) := Val.ptr f.helper
abbrev leaf (f : Frame) := Val.ptr f.p
abbrev indices (f : Frame) := Val.slicePtr f.q f.len
abbrev args (f : Frame) := [f.handle,f.leaf,f.indices]
abbrev argTags (f : Frame) := [f.helperTag,f.leafTag,f.indicesTag]
abbrev width (f : Frame) := if f.fixed then some 8 else none
abbrev widthVal (f : Frame) := Val.optionVal (f.width.map usize)
abbrev widthTag (f : Frame) : TbTagVal := if f.fixed then .some .none else .none

abbrev slots (f : Frame)
    (result n b pair acc ix disposition empty check merge count size key value page loan
      whole final service : LocalSlot) :=
  [result,live f.handle,live f.leaf,live f.indices,n,b,pair,acc,ix,disposition,
    empty,check,merge,count,size,key,value,page,loan,whole,final,service]

abbrev tags (f : Frame) (pair acc ix key value loan service : TbTagVal) :=
  [TbTagVal.none,f.helperTag,f.leafTag,f.indicesTag,.none,.none,pair,acc,ix,.none,
    .none,.none,.none,.none,.none,key,value,.none,loan,.none,.none,service]

abbrev noTags (f : Frame) := f.tags .none .none .none .none .none .none .none

abbrev initial (f : Frame) (s : StateTb) :=
  f.k.atPc s f.id 0 0 (f.slots unset dead dead dead dead dead dead dead dead dead
    dead dead dead dead dead dead dead dead unset) f.noTags

abbrev preparing (f : Frame) (n b : Nat) (key value page loan service : LocalSlot) :=
  f.slots unset (word n) (word b) dead dead dead unset unset dead unset
    (word n) (word b) key value page loan dead dead service

abbrev serviceSlots (f : Frame) (n b : Nat) (page loan service : LocalSlot) :=
  f.preparing n b (live f.widthVal) (live f.widthVal) page loan service

abbrev serviceTags (f : Frame) (loan service : TbTagVal) :=
  f.tags .none .none .none f.widthTag f.widthTag loan service

abbrev atService (f : Frame) (s : StateTb) (n b : Nat) :=
  f.k.atPc s f.id 5 0 (f.serviceSlots n b dead dead unset) (f.serviceTags .none .none)

abbrev afterService (f : Frame) (s : StateTb) (n b : Nat) (ptr : PtrVal)
    (tag : TbTagVal) (pageSize : Nat) :=
  f.k.atPc s f.id 6 0 (f.serviceSlots n b (word pageSize) unset (live (.ptr ptr)))
    (f.serviceTags .none tag)

end Frame
end Removals.Plan
