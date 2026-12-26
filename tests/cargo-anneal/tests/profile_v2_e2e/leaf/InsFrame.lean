-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadWidth
public import RetIds

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

/-- The protected data slice and by-value width arguments of the real
LeafAccessor::new. The constructor reads its own count from bytes 2..4. -/
structure Make where
  k : Link
  p : PtrVal
  len : UInt64
  fmt : Layout
  loan : TbTagVal
  kt : TbTagVal
  vt : TbTagVal

noncomputable abbrev prog := entryProgForBody program leafConstructorRoot

namespace Make

abbrev page (a : Make) := Val.slicePtr a.p a.len
abbrev key (a : Make) := optWidth a.fmt.keyWidth
abbrev val (a : Make) := optWidth a.fmt.valueWidth

abbrev slots (a : Make) (o n word16 arr res input piece buf span data k v count : LocalSlot) :=
  [o,live a.page,live a.key,live a.val,dead,dead,dead,dead,dead,dead,unset,unset,dead,
    unset,dead,dead,dead,dead,dead,unset] ++ assertEqSlots ++
    [n,word16,arr,res,input,piece,buf,span,data,k,v,count,unset] ++ assertEqCopies

abbrev tags (a : Make) (o input piece buf data k v : TbTagVal) :=
  [o,a.loan,a.kt,a.vt] ++ List.replicate 28 .none ++
    [input,piece,buf,.none,data,k,v,.none,.none,.none,.none]

abbrev clean (a : Make) := a.tags .none .none .none .none .none .none .none

abbrev args (a : Make) := [a.page,a.key,a.val]

abbrev initial (a : Make) (s : StateTb) :=
  a.k.atPc s leafConstructorId 0 0 (a.slots unset dead dead dead dead dead dead dead dead dead dead dead dead) a.clean

abbrev atBuf (a : Make) (s : StateTb) (i : Nat) (buf span : LocalSlot) (t : TbTagVal) :=
  a.k.atPc s leafConstructorId 6 i (a.slots unset unset unset unset unset unset unset buf span dead dead dead dead)
    (a.tags .none .none .none t .none .none .none)

abbrev lent (a : Make) (s : StateTb) (t : TbTagVal) :=
  a.atBuf s 12 (live a.page) (live (halfOpen 2 4)) t

variable {a : Make} {s : StateTb} {raw : Bytes}


end Make
end Insert
