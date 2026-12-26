-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PageIndex

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed

abbrev numberTag := TbTagVal.seq [.none,.none,.none]
abbrev filled := numberTag :: inputTag :: List.replicate 23 TbTagVal.none

abbrev regionSlot (n : Nat) := live (field .i32 (pgRegion n))
abbrev written (xs : Bytes) (out a b c : LocalSlot) :=
  [out,live (array xs),wholeWord xs,dead,ordSlot (littleEndian xs),dead,dead,unset,unset,
    indexSlot (littleEndian xs),dead,dead,dead,dead,dead,unset,regionSlot (littleEndian xs),
    dead,dead,dead,unset,unset,a,b,c]

abbrev beforeFields (k : Link) (s : StateTb) (xs : Bytes) :=
  let n := littleEndian xs
  k.atPc s pageDef 6 12 (written xs unset (regionSlot n) (indexSlot n) (ordSlot n)) flatTags

abbrev afterFields (k : Link) (s : StateTb) (xs : Bytes) :=
  k.atPc s pageDef 6 13 (written xs (live (number xs)) unset unset unset) filled

abbrev pageEnd (k : Link) (s : StateTb) (xs : Bytes) :=
  k.atPc s pageDef 6 20 (callSlots xs (live (number xs)) dead dead dead dead dead) filled

variable {xs : Bytes}

theorem get_region (entry : Nat) (k : Link) (s : StateTb) (size : xs.length = 8) :
    Steps (entryProgForBody program entry) (beforeRegion k s xs) (beforeFields k s xs) := by
  have h : Long (littleEndian xs) := u64_bound size
  have good := field_valid (reg_ok (littleEndian xs))
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr (.inl rfl)) rfl rfl (shr_region h)) (field_valid (high_ok h))
    rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr (.inr rfl)) rfl rfl (region_bits h)) (field_valid (region_ok _))
    rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (cast_field rfl (reg_ok _) (region_ok _)) good rfl rfl rfl rfl) ?_
  refine Steps.move (t := k.atPc s pageDef 6 6 (written xs unset dead dead dead) flatTags)
    rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl good rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (field_valid (index_ok _))
    rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (field_valid (order_ok h))
    rfl rfl rfl rfl)

private theorem aggregate {s : StateTb} {ls ls' : List LocalSlot}
    {ts ts' : List TbTagVal} {args : List Operand} {n : Nat}
    (input : evalArgOperandsTb pageBody.locals ls ts s args =
      .ok ([(short,field .i32 (pgRegion n)),(short,field .i32 (pgIndex n)),
        (.int .i8 false,field .i8 (pgOrder n))],[.none,.none,.none],ls',ts',s))
    (h : Long n) :
    evalRvalueTb {} (some 0) pageBody.locals ls ts s pageTy (.aggregateStruct pageTy args) [] =
      .ok (code n,numberTag,ls',ts',s) := by
  have values : checkValV2List
      [field .i32 (pgRegion n),field .i32 (pgIndex n),field .i8 (pgOrder n)]
      [short,short,.int .i8 false] = true := code_ok h
  dsimp only [evalRvalueTb]
  rw [input]
  change (if !checkValV2List [field .i32 (pgRegion n), field .i32 (pgIndex n),
      field .i8 (pgOrder n)] [short,short,.int .i8 false] then
        Except.error FaultKind.unsupported else Except.ok (code n,numberTag,ls',ts',s)) = _
  rw [values]
  rfl

theorem assemble (entry : Nat) (k : Link) (s : StateTb) (size : xs.length = 8) :
    Steps (entryProgForBody program entry) (beforeFields k s xs) (afterFields k s xs) := by
  exact Steps.one (assignAt (body := pageBody) rfl rfl rfl rfl rfl rfl
    (aggregate rfl (u64_bound size)) (valid size) rfl rfl rfl rfl)

theorem finish (entry : Nat) (k : Link) (s : StateTb) (xs : Bytes) :
    Steps (entryProgForBody program entry) (afterFields k s xs) (pageEnd k s xs) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := k.atPc s pageDef 6 16
    (written xs (live (number xs)) dead dead dead) filled) rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

/-- Every eight-byte input reaches the PageNumber return terminator,
preserving the call stack below this frame, the memory and the loans. -/
theorem page_number (entry : Nat) (k : Link) (s : StateTb) {xs : Bytes}
    (size : xs.length = 8) :
    Steps (entryProgForBody program entry) (pageStart k s xs) (pageEnd k s xs) := by
  refine (load entry k s size).thenDo ?_
  refine (check_shift entry k s size).thenDo ?_
  refine (get_order entry k s size).thenDo ?_
  refine (extract_index entry k s size).thenDo ?_
  refine (checked entry k s xs).thenDo ?_
  refine (unwrap entry k s xs).thenDo ?_
  refine (check_region entry k s size).thenDo ?_
  refine (get_region entry k s size).thenDo ?_
  refine (assemble entry k s size).thenDo ?_
  exact finish entry k s xs

end Branch
