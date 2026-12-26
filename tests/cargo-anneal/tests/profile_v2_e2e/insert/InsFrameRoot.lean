-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsData
public import BranchMemory
public import InsSpace

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


/-- Entry arguments of the pinned PageImpl instantiation. Width tags
are the tags assigned by tbStampValFromRoots to Option<usize>. -/
structure Input where
  pid : Nat
  off : UInt64
  pos : Nat
  fmt : Layout
  key : PtrVal
  keyLen : UInt64
  value : PtrVal
  valLen : UInt64

abbrev label (w : Option Nat) := if w.isSome then TbTagVal.some .none else TbTagVal.none

namespace Input

abbrev page (d : Input) := argument d.pid d.off
abbrev wk (d : Input) := optWidth d.fmt.keyWidth
abbrev wv (d : Input) := optWidth d.fmt.valueWidth
abbrev tk (d : Input) := label d.fmt.keyWidth
abbrev tv (d : Input) := label d.fmt.valueWidth
abbrev k (d : Input) := Val.slicePtr d.key d.keyLen
abbrev v (d : Input) := Val.slicePtr d.value d.valLen

abbrev args (d : Input) := [d.page,usize d.pos,d.wk,d.wv,d.k,d.v]
abbrev query (d : Input) (cm : CallerMemory) : Query := ⟨d.args,cm⟩
abbrev types := [Branch.pageRef,uint,widthTy,widthTy,slice,slice]
abbrev total (d : Input) := Space.changeBytes d.fmt d.keyLen.toNat d.valLen.toNat

end Input

abbrev outer : Link := ⟨1,none,none,[]⟩

structure Inspect where
  d : Input
  pt : TbTagVal
  kt : TbTagVal
  vt : TbTagVal

namespace Inspect

abbrev loans (f : Inspect) := [f.pt,.none,f.d.tk,f.d.tv,f.kt,f.vt]
abbrev head (f : Inspect) (out wk wv ac : LocalSlot) :=
  [out,live f.d.page,word f.d.pos,wk,wv,live f.d.k,live f.d.v,ac]
abbrev labels (f : Inspect) (wk wv ac : TbTagVal) :=
  [.none,f.pt,.none,wk,wv,f.kt,f.vt,ac]
abbrev first (f : Inspect) (out ac : LocalSlot) :=
  f.head out (live f.d.wk) (live f.d.wv) ac
abbrev entryTags (f : Inspect) (ac : TbTagVal := .none) :=
  f.labels f.d.tk f.d.tv ac

abbrev tail29 : List LocalSlot :=
  [dead,dead,dead,dead,dead,dead,dead,unset,dead,dead,dead,dead,dead,unset,
    dead,dead,dead,dead,unset,dead,dead,dead,dead,unset,dead,dead,dead,dead,
    dead,dead,dead,dead,unset,dead,unset,dead,dead]

abbrev tail13 : List LocalSlot :=
  [dead,dead,dead,dead,dead,unset,dead,dead,dead,dead,dead,dead,dead,dead,dead,unset]
    ++ tail29

abbrev opening (f : Inspect) (ac view data page wk wv : LocalSlot) :=
  f.first unset ac ++ [view,data,page,wk,wv] ++ tail13

abbrev tags (f : Inspect) (ac view data page wk wv : TbTagVal) :=
  f.entryTags ac ++ [view,data,page,wk,wv] ++ List.replicate 53 .none

abbrev clean (f : Inspect) := f.tags .none .none .none .none .none .none

abbrev initial (f : Inspect) (s : StateTb) :=
  outer.atPc s 2 0 0 (f.opening dead dead dead dead dead dead) f.clean

theorem ready (f : Inspect) :
    initLocalsLoop body_2 f.d.args 0 body_2.locals = f.opening dead dead dead dead dead dead ∧
    tbInitCallLocalTags 6 f.loans 0 body_2.locals = f.clean := ⟨rfl,rfl⟩

end Inspect
end Insert
