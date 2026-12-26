-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsCodec
public import LeafEntry

@[expose] public section

namespace Insert.Codec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Search.Caller (contents)
variable {n : Nat} {fmt : Layout} {p : PtrVal} {len : UInt64}

private theorem put {ty : MirTy} {v : Val} {a : Nat} {tail : List Nat}
    {types : List MirTy} {vs : List Val} {src bs mid dst : List AllocByte}
    (enc : encodeValV2 .little ty v = .ok bs)
    (overwrite : overwriteBytesAt src a bs = some mid)
    (rest : encodeStructFieldsV2 .little mid tail types vs = .ok dst) :
    encodeStructFieldsV2 .little src (a :: tail) (ty :: types) (v :: vs) = .ok dst := by
  change (match encodeValV2 .little ty v with
    | .error k => Except.error k
    | .ok bytes => match overwriteBytesAt src a bytes with
      | none => Except.error FaultKind.unsupported
      | some next => encodeStructFieldsV2 .little next tail types vs) = _
  rw [enc]
  dsimp only
  rw [overwrite]
  exact rest

theorem size (fmt : Layout) (p : PtrVal) (len : UInt64) (n : Nat) :
    (payload fmt p len n).length = 56 := by
  unfold payload
  cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl

theorem encode (ok : WidthsOk fmt) (fit : Fits n) (check : checkValV2 (.slicePtr p len) slice = true) :
    encodeValV2 .little leaf (contents fmt n p len) = .ok (payload fmt p len n) := by
  let a : Make := ⟨⟨0,none,none,[]⟩,p,len,fmt,.none,.none,.none⟩
  have valid : checkValV2 (contents fmt n p len) leaf = true := a.valid check ok fit
  change (if !checkValV2 (contents fmt n p len) leaf then Except.error FaultKind.unsupported
    else encodeStructFieldsV2 .little (List.replicate 56 .uninit) [32,0,16,48]
      [slice,widthTy,widthTy,uint] [.slicePtr p len,optWidth fmt.keyWidth,
        optWidth fmt.valueWidth,usize n]) = _
  rw [valid,ite_bool_false (show (!true) = false from rfl)]
  let rest := widePtr p len ++ List.replicate 8 AllocByte.uninit
  let first := List.replicate 32 AllocByte.uninit ++ rest
  let next := width fmt.keyWidth ++ List.replicate 16 AllocByte.uninit ++ rest
  let pair := width fmt.keyWidth ++ width fmt.valueWidth ++ rest
  refine put (mid := first) (encSlice check) rfl ?_
  refine put (mid := next) (encWidth ok.key) ?_ ?_
  · unfold next
    cases fmt.keyWidth <;> rfl
  refine put (mid := pair) (encWidth ok.val) ?_ ?_
  · unfold pair next
    cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl
  refine put (mid := payload fmt p len n) (encNum fit.valid) ?_ rfl
  unfold payload pair
  cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl

end Insert.Codec
