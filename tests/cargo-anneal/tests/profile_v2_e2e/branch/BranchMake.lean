-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchRead
public import ReadWidth

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

/-- BranchAccessor::new takes a shared PageImpl and an optional fixed
key width. The link and the unit entry are left open for nested uses. -/
structure Build where
  entry : Nat
  k : Link
  id : Nat
  off : UInt64
  loan : TbTagVal
  width : Option Nat
  tag : TbTagVal

namespace Build

noncomputable abbrev prog (a : Build) := entryProgForBody program a.entry
abbrev page (a : Build) := argument a.id a.off
abbrev key (a : Build) := optWidth a.width
abbrev value (a : Build) (n : Nat) := Val.tuple [a.page,usize n,a.key]
abbrev resultTag (a : Build) (t : TbTagVal) := TbTagVal.seq [t,.none,a.tag]

abbrev prefixSlots (a : Build) (o tmp test : LocalSlot) :=
  [o,live a.page,live a.key,tmp,test,dead,dead,dead,dead,dead,dead,
    unset,unset,dead,unset,dead,dead,dead,dead,dead,unset] ++ assertEqSlots

abbrev slots (a : Build) (o n w arr res input piece buf data page span arg count width : LocalSlot) :=
  a.prefixSlots o dead dead ++ [n,w,arr,res,input,piece,buf,data,page,span,arg,count,width,unset] ++
    assertEqCopies

abbrev tags (a : Build) (o input piece buf data page arg : TbTagVal) :=
  [o,a.loan,a.tag] ++ List.replicate 30 .none ++
    [input,piece,buf,data,page,.none,arg,.none,.none,.none,.none,.none]

abbrev clean (a : Build) := a.tags .none .none .none .none .none .none .none

abbrev debugPc (a : Build) (s : StateTb) (bb pc : Nat) (tmp test : LocalSlot) :=
  a.k.atPc s 9 bb pc
    (a.prefixSlots unset tmp test ++ List.replicate 13 dead ++ [unset] ++ assertEqCopies) a.clean

abbrev initial (a : Build) (s : StateTb) := a.debugPc s 0 0 dead dead

theorem skipDebug (a : Build) (s : StateTb) :
    Steps a.prog (a.initial s) (a.debugPc s 7 2 dead dead) := by
  refine Steps.move (t := a.debugPc s 0 1 unit dead) rfl ?_
  refine Steps.move (t := a.debugPc s 0 2 unit unset) rfl ?_
  refine Steps.move (t := a.debugPc s 0 3 unit (flag false)) rfl ?_
  refine Steps.move (t := a.debugPc s 6 0 unit unset) rfl ?_
  refine Steps.move (t := a.debugPc s 6 1 unit unset) rfl ?_
  refine Steps.move (t := a.debugPc s 7 0 unit unset) rfl ?_
  refine Steps.move (t := a.debugPc s 7 1 unit dead) rfl ?_
  exact Steps.one rfl

abbrev atPage (a : Build) (s : StateTb) (bb i : Nat) (out loan : LocalSlot) (t b : TbTagVal) :=
  a.k.atPc s 9 bb i
    (a.slots unset unset unset unset unset unset unset unset out loan dead dead dead dead)
    (a.tags .none .none .none .none t b .none)

abbrev invoke (a : Build) (s : StateTb) (t : TbTagVal) :=
  a.atPage s 7 12 unset (live a.page) .none t

abbrev loaded (a : Build) (s : StateTb) (v : Val) (t : TbTagVal) :=
  a.atPage s 8 0 (live v) unset t .none

theorem enter (a : Build) (s : StateTb) :
    Steps a.prog (a.initial s) (a.atPage s 7 11 unset unset .none .none) := by
  let first := a.k.atPc s 9 7 5
    (a.slots unset unset unset unset dead dead dead dead dead dead dead dead dead dead) a.clean
  let second := a.k.atPc s 9 7 8
    (a.slots unset unset unset unset unset unset unset dead dead dead dead dead dead dead) a.clean
  have opened : Steps a.prog (a.debugPc s 7 2 dead dead) first :=
    Steps.move rfl (Steps.move rfl (Steps.one rfl))
  have next : Steps a.prog first second := Steps.move rfl (Steps.move rfl (Steps.one rfl))
  refine (a.skipDebug s).thenDo (opened.thenDo (next.thenDo ?_))
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

end Build

end Branch
