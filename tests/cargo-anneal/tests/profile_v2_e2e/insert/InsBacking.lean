-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsNumber
public import InsImage

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (Buffer handle pageImplTy address arcTy)
open Search.Caller (lane prepend)

variable {m : MemoryState} {s u : StateTb} {aid pg : Nat} {off len : UInt64} {p : PtrVal}
    {raw : Bytes} {d : Input} {tag : TbTagVal}

abbrev object (p : PtrVal) (len : UInt64) (pg : PageNo) :=
  Val.tuple [handle p len,Number.value pg]

private theorem plain : ∀ bytes : List AllocByte, tbBytesHaveNoProv bytes = true →
    anyByteHasProv bytes = false
  | [], _ => rfl
  | .uninit :: bs, h => plain bs h
  | .init _ none :: bs, h => plain bs h
  | .init _ (some _) :: _, h => by cases h

theorem numberImage (field : Field m aid off 0 16 arcTy (handle p len) 32)
    (data : Number.Stored m aid off pg) :
    ∃ a, SharedBorrow.InMemory m aid off.toNat 32 3 a ∧
      decodeValV2 .little pageImplTy ((a.bytes.drop off.toNat).take 32) =
        .ok (some (object p len pg)) ∧
      anyByteHasProv ((((a.bytes.drop off.toNat).take 32).drop 8).take 8) = false := by
  let ⟨a,base,_,last,_⟩ := data.backing
  let bs := (a.bytes.drop off.toNat).take 32
  have size : bs.length = 32 := list_drop_take_len off.toNat 32 a.bytes base.bound
  have number : decodeValV2 .little ty_6 ((bs.drop 16).take 12) =
      .ok (some (Number.value pg)) := by
    unfold bs
    rw [SharedBorrow.subfield (show 16 + 12 ≤ 32 by decide)]
    exact last
  have tail : decodeStructFieldsV2 .little bs [16] [ty_6] =
      .ok (some [Number.value pg]) := by
    rw [decodeStructFieldsV2,show layoutOfTyV2 ty_6 = some ⟨12,2⟩ from rfl]
    dsimp only
    rw [number]
    rfl
  have decoded : decodeStructFieldsV2 .little bs [0,16] [arcTy,ty_6] =
      .ok (some [handle p len,Number.value pg]) :=
    prepend field.layout (lane base field) tail
  refine ⟨a,base,?_,?_⟩
  · change (if !Nat.beq bs.length 32 then Except.error FaultKind.unsupported
      else match decodeStructFieldsV2 .little bs [0,16] [arcTy,ty_6] with
      | .error k => Except.error k
      | .ok none => .ok none
      | .ok (some vs) => .ok (some (Val.tuple vs))) = _
    rw [size,decoded]
    rfl
  · let ⟨b,view,_,_,prov⟩ := field.backing
    have same := Option.some.inj (base.find.symm.trans view.find)
    subst b
    let part := (a.bytes.drop off.toNat).take 16
    change (tbBytesHaveNoProv ((((part.take 16).drop 8).take 8)) && true) = true at prov
    rw [V2Memory.Internal.list_take_take_le 16 16 _ (Nat.le_refl _),Bool.and_true] at prov
    rw [SharedBorrow.subfield (show 8+8 ≤ 16 by decide)] at prov
    rw [SharedBorrow.subfield (show 8+8 ≤ 32 by decide)]
    exact plain _ prov

theorem pageValid (b : Buffer s aid off p len raw) (data : Number.Stored s.mem aid off pg) :
    refValidInMemTb s.mem .shared pageImplTy (argument aid off) {} none [] = .ok () := by
  let ⟨a,base,dec,metadata⟩ := numberImage b.field data
  have ok : checkRefAllocTb s.mem aid off.toNat 32 (some 3) .shared = .ok a := by
    unfold checkRefAllocTb
    rw [base.find]
    dsimp only
    have bound : isInBounds a off.toNat 32 = true := nat_ble_true base.bound
    rw [base.live,bound,base.aligned]
    rfl
  change (match checkRefAllocTb s.mem aid off.toNat 32 (some 3) .shared with
    | .error k => Except.error k
    | .ok a => tbDecodeOwnedValid s.mem false [aid] pageImplTy
        ((a.bytes.drop off.toNat).take 32)) = .ok ()
  rw [ok]
  dsimp only [tbDecodeOwnedValid]
  rw [show profileV2TargetEndian = .little from rfl,dec]
  have guard : tbArcFieldsValid s.mem pageImplTy (object p len pg)
      ((a.bytes.drop off.toNat).take 32) = true := by
    change ((true && !anyByteHasProv ((((a.bytes.drop off.toNat).take 32).drop 8).take 8) &&
      tbByteArcValid s.mem p len) && true) = true
    rw [metadata,b.valid]
    rfl
  dsimp only
  rw [guard]
  rfl

end Insert
