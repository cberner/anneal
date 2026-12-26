-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PageConvert

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed

abbrev tailSlots := [dead,dead,dead,dead,dead,dead,unset,dead,dead,
  dead,dead,unset,unset,dead,dead,dead]

abbrev callSlots (xs : Bytes) (out raw arr order a b : LocalSlot) :=
  [out,live (array xs),raw,arr,order,a,b,unset,unset] ++ tailSlots

abbrev flatTags := TbTagVal.none :: inputTag :: List.replicate 23 TbTagVal.none

abbrev pageStart (k : Link) (s : StateTb) (xs : Bytes) :=
  k.atPc s pageDef 0 0 (callSlots xs unset dead dead dead dead dead) flatTags

theorem initial (k : Link) (s : StateTb) (xs : Bytes) :
    k.atPc s pageDef 0 0 (initLocalsLoop pageBody [array xs] 0 pageBody.locals)
      (tbInitCallLocalTags 1 [inputTag] 0 pageBody.locals) = pageStart k s xs := rfl

abbrev wholeWord (xs : Bytes) := live (long (littleEndian xs))

abbrev afterLoad (k : Link) (s : StateTb) (xs : Bytes) :=
  k.atPc s pageDef 1 0 (callSlots xs unset (wholeWord xs) unset dead dead dead) flatTags

abbrev afterAssert (k : Link) (s : StateTb) (xs : Bytes) :=
  k.atPc s pageDef 2 0 (callSlots xs unset (wholeWord xs) dead unset unset (wholeWord xs)) flatTags

abbrev ordSlot (n : Nat) := live (field .i8 (pgOrder n))

abbrev afterOrder (k : Link) (s : StateTb) (xs : Bytes) :=
  k.atPc s pageDef 3 0 [unset, live (array xs), wholeWord xs, dead, ordSlot (littleEndian xs),
    dead,dead,unset,unset,unset,unset,unset,wholeWord xs,unset,ordSlot (littleEndian xs),
    unset,dead,dead,dead,dead,unset,unset,dead,dead,dead] flatTags

variable {xs : Bytes}

theorem load (entry : Nat) (k : Link) (s : StateTb) (size : xs.length = 8) :
    Steps (entryProgForBody program entry) (pageStart k s xs) (afterLoad k s xs) := by
  let st := k.atPc s pageDef 0 3 (callSlots xs unset unset (live (array xs)) dead dead dead)
    ([.none,inputTag,.none,inputTag] ++ List.replicate 21 .none)
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := st) (assignAt rfl rfl rfl rfl rfl rfl rfl (valid_input size)
    rfl rfl rfl rfl) ?_
  exact Steps.one (eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (from_bytes st size) (write_at (field_valid (w := .i64) (u64_bound size)) rfl rfl rfl rfl))

theorem check_shift (entry : Nat) (k : Link) (s : StateTb) (size : xs.length = 8) :
    Steps (entryProgForBody program entry) (afterLoad k s xs) (afterAssert k s xs) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := k.atPc s pageDef 1 4
    (callSlots xs unset (wholeWord xs) dead unset unset unset) flatTags) rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl
    (field_valid (w := .i64) (u64_bound size)) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem get_order (entry : Nat) (k : Link) (s : StateTb) (size : xs.length = 8) :
    Steps (entryProgForBody program entry) (afterAssert k s xs) (afterOrder k s xs) := by
  have h : Long (littleEndian xs) := u64_bound size
  have lt : Long (pgOrder (littleEndian xs)) := Nat.lt_trans (pg_order h) (by decide)
  have current := field_valid (order_ok h)
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr (.inl rfl)) rfl rfl (shr_order h)) (field_valid lt) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (cast_field rfl (order_ok h) lt) current rfl rfl rfl rfl) ?_
  refine Steps.move (t := k.atPc s pageDef 2 4
    (callSlots xs unset (wholeWord xs) dead (ordSlot (littleEndian xs)) dead dead)
    flatTags) rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := k.atPc s pageDef 2 8
    [unset,live (array xs),wholeWord xs,dead,ordSlot (littleEndian xs),dead,dead,unset,unset,
      unset,unset,unset,unset,dead,dead,unset,dead,dead,dead,dead,unset,unset,dead,dead,dead]
    flatTags) rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (field_valid h) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl current rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inl rfl) rfl rfl (shift_lt h)) rfl rfl rfl rfl rfl) ?_
  exact Steps.one rfl

end Branch
