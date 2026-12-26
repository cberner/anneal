-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PageLoad

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed

abbrev indexSlots (xs : Bytes) (index converted masked : LocalSlot) :=
  [unset, live (array xs), wholeWord xs, dead, ordSlot (littleEndian xs),
    dead,dead,unset,unset,index,converted,masked,dead,dead,dead,unset,dead,dead,dead,dead,
    unset,unset,dead,dead,dead]

abbrev afterBits (k : Link) (s : StateTb) (xs : Bytes) :=
  k.atPc s pageDef 3 5 (indexSlots xs unset unset
    (live (long (pgIndex (littleEndian xs))))) flatTags

abbrev afterCheck (k : Link) (s : StateTb) (xs : Bytes) :=
  k.atPc s pageDef 4 0 (indexSlots xs unset (live (checkedIndex (littleEndian xs))) unset) flatTags

abbrev indexSlot (n : Nat) := live (field .i32 (pgIndex n))

abbrev afterIndex (k : Link) (s : StateTb) (xs : Bytes) :=
  k.atPc s pageDef 5 0 (indexSlots xs (indexSlot (littleEndian xs)) unset dead) flatTags

abbrev beforeRegion (k : Link) (s : StateTb) (xs : Bytes) :=
  k.atPc s pageDef 6 0 [unset, live (array xs), wholeWord xs, dead, ordSlot (littleEndian xs),
    dead,dead,unset,unset,indexSlot (littleEndian xs),dead,dead,dead,dead,dead,
    unset,unset,unset,unset,wholeWord xs,unset,unset,dead,dead,dead] flatTags

variable {xs : Bytes}

theorem extract_index (entry : Nat) (k : Link) (s : StateTb) (size : xs.length = 8) :
    Steps (entryProgForBody program entry) (afterOrder k s xs) (afterBits k s xs) := by
  have h : Long (littleEndian xs) := u64_bound size
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr (.inl rfl)) rfl rfl (shr_mask h))
    (field_valid (mask_ok _)) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr (.inr rfl)) rfl rfl (index_bits h))
    (field_valid (masked_ok _)) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem checked (entry : Nat) (k : Link) (s : StateTb) (xs : Bytes) :
    Steps (entryProgForBody program entry) (afterBits k s xs) (afterCheck k s xs) := by
  let st := afterBits k s xs
  exact Steps.one (eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (to_index st (littleEndian xs)) (write_at (valid_narrow _) rfl rfl rfl rfl))

theorem unwrap (entry : Nat) (k : Link) (s : StateTb) (xs : Bytes) :
    Steps (entryProgForBody program entry) (afterCheck k s xs) (afterIndex k s xs) := by
  let st := k.atPc s pageDef 4 1 (indexSlots xs unset (live (checkedIndex (littleEndian xs)))
    dead) flatTags
  refine Steps.move (t := st) rfl ?_
  exact Steps.one (eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (unwrap_index st (littleEndian xs)) (write_at (field_valid (index_ok _)) rfl rfl rfl rfl))

theorem check_region (entry : Nat) (k : Link) (s : StateTb) (size : xs.length = 8) :
    Steps (entryProgForBody program entry) (afterIndex k s xs) (beforeRegion k s xs) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := k.atPc s pageDef 5 5
    [unset,live (array xs),wholeWord xs,dead,ordSlot (littleEndian xs),
      dead,dead,unset,unset,indexSlot (littleEndian xs),dead,dead,dead,dead,dead,
      unset,unset,unset,unset,unset,unset,unset,dead,dead,dead] flatTags) rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl
    (field_valid (w := .i64) (u64_bound size)) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

end Branch
