-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsEncode
public import LeafGrow
public import LeafFrame

@[expose] public section

namespace Insert.Codec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Search.Caller (Image)

abbrev layout : LayoutData := ⟨56,3⟩

variable {s : StateTb} {id n : Nat} {fmt : Layout} {p : PtrVal}
  {raw : Bytes} {len : UInt64} {t : TbTagVal}

private theorem keyData (fmt : Layout) (p : PtrVal) (len : UInt64) (n : Nat) :
    ((payload fmt p len n).drop 0).take 16 = width fmt.keyWidth := by
  unfold payload
  cases fmt.keyWidth <;> rfl

private theorem valData (fmt : Layout) (p : PtrVal) (len : UInt64) (n : Nat) :
    ((payload fmt p len n).drop 16).take 16 = width fmt.valueWidth := by
  unfold payload
  cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl

private theorem sliceData (fmt : Layout) (p : PtrVal) (len : UInt64) (n : Nat) :
    ((payload fmt p len n).drop 32).take 16 = widePtr p len := by
  unfold payload
  cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl

private theorem indexData (fmt : Layout) (p : PtrVal) (len : UInt64) (n : Nat) :
    ((payload fmt p len n).drop 48).take 8 = scalar n := by
  unfold payload
  cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl

private theorem plainWidth (w : Option Nat) :
    tbValBytesProvOk (width w) (optWidth w) widthTy = true := by cases w <;> rfl

abbrev Located (p : PtrVal) := ∃ id off, p = ⟨some id,off,.isize⟩

theorem image (ok : WidthsOk fmt) (key : ∀ w, fmt.keyWidth = some w → Fits w)
    (cap : n ≤ 65535) (page : View s (.slicePtr p len) t raw) (loc : Located p)
    (limit : LimitedAt s.mem p)
    (stored : findAllocation id s.mem.allocations =
      some (Promotion.stored id layout (payload fmt p len n))) :
    Image s.mem id 0 fmt raw n p len := by
  let a := Promotion.stored id layout (payload fmt p len n)
  let ⟨q,l,eq,plain⟩ := page.data
  cases eq
  have base : SharedBorrow.InMemory s.mem id 0 56 3 a :=
    ⟨stored,rfl,Nat.le_of_eq (size fmt p len n).symm,rfl⟩
  have bound : a.bytes.length < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq (size fmt p len n)) (by decide)
  refine ⟨⟨rfl,by decide,a,base,bound,?_⟩,⟨rfl,by decide,a,base,bound,?_⟩,
    ⟨rfl,by decide,a,base,bound,?_⟩,⟨a,base,bound,?_,?_⟩,key,cap,plain,page.check,limit⟩
  · rw [show (a.bytes.drop (startByte 0 0)).take 16 = _ from keyData fmt p len n]
    exact ⟨decWidth ok.key,plainWidth _⟩
  · rw [show (a.bytes.drop (startByte 0 2)).take 16 = _ from valData fmt p len n]
    exact ⟨decWidth ok.val,plainWidth _⟩
  · rw [show (a.bytes.drop (startByte 0 4)).take 16 = _ from sliceData fmt p len n]
    let ⟨aid,off,ptr⟩ := loc
    rw [ptr]
    exact ⟨decSlice aid off len,rfl⟩
  · rw [show (a.bytes.drop ((0 : UInt64).toNat + 48)).take 8 = _ from indexData fmt p len n]
    have fit : Fits n := Nat.lt_of_le_of_lt cap (by decide)
    exact decNum fit.valid
  · rw [show (a.bytes.drop ((0 : UInt64).toNat + 48)).take 8 = _ from indexData fmt p len n]
    rfl

end Insert.Codec
