-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsNewArray

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

structure WidthsOk (fmt : Layout) : Prop where
  key : checkValV2 (optWidth fmt.keyWidth) widthTy = true
  val : checkValV2 (optWidth fmt.valueWidth) widthTy = true

namespace Make

variable {s : StateTb} {a : Make} {raw : Bytes} {n : Nat}

abbrev value (a : Make) (n : Nat) :=
  Val.tuple [a.page,a.key,a.val,usize n]

abbrev resultTag (a : Make) (t : TbTagVal) :=
  TbTagVal.seq [t,a.kt,a.vt,.none]

theorem valid (a : Make) (page : checkValV2 a.page slice = true)
    (ok : WidthsOk a.fmt) (fit : Fits n) :
    checkValV2 (a.value n) leaf = true := by
  change (checkValV2 a.page slice && (checkValV2 (optWidth a.fmt.keyWidth) widthTy &&
    (checkValV2 (optWidth a.fmt.valueWidth) widthTy && (checkValV2 (usize n) uint && true)))) = true
  rw [page,ok.key,ok.val,fit.valid]
  rfl

abbrev finalSlots (a : Make) (n : Nat) :=
  a.slots (live (a.value n)) dead dead dead dead dead dead dead dead dead dead dead dead

abbrev readyPage (a : Make) (s : StateTb) (n : Nat) (t : TbTagVal) :=
  a.k.atPc s leafConstructorId 10 6
    (a.slots unset (word n) dead dead dead dead dead dead dead (live a.page) dead dead dead)
    (a.tags .none .none .none .none t .none .none)

abbrev finished (a : Make) (s : StateTb) (n : Nat) (t : TbTagVal) :=
  a.k.atPc s leafConstructorId 10 18 (a.finalSlots n)
    (a.tags (a.resultTag t) .none .none .none .none .none .none)

end Make
end Insert
