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
public import Anneal.MirSymExec.V2.Program.Option
public import Anneal.MirWp.LeBytesBridge

@[expose] public section

namespace Insert.Codec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

open Anneal.MirSymExec.V2 Anneal.MirSymExec.V2.ProgramExec

/-- The accessor is spilled to a 56-byte slot. Its two option fields
are stored first, followed by the slice and the pair count. -/
noncomputable abbrev rawWord (n : Nat) (prov : Option AllocId := none) :=
  (encodeUInt .little 8 n).map (fun b => AllocByte.init b prov)

noncomputable abbrev scalar (n : Nat) := rawWord (BitVec.ofNat 128 n).toNat

noncomputable def width : Option Nat → List AllocByte
  | none => rawWord 0 ++ List.replicate 8 .uninit
  | some n => rawWord 1 ++ scalar n

noncomputable abbrev widePtr (p : PtrVal) (len : UInt64) :=
  rawWord p.offsetBytes.toNat p.allocId ++ rawWord len.toNat

noncomputable abbrev payload (fmt : Layout) (p : PtrVal) (len : UInt64) (n : Nat) :=
  width fmt.keyWidth ++ width fmt.valueWidth ++ widePtr p len ++ scalar n

variable {n : Nat} {w : Option Nat} {p : PtrVal} {len : UInt64}

theorem encNum (h : checkValV2 (usize n) uint = true) :
    encodeValV2 .little uint (usize n) = .ok (scalar n) := by
  change (if !checkValV2 (usize n) uint then Except.error FaultKind.unsupported
    else if !checkVal (usize n) uint then Except.error FaultKind.unsupported
    else Except.ok (scalar n)) = _
  rw [h,show checkVal (usize n) uint = true from h]
  rfl

theorem decNum (h : checkValV2 (usize n) uint = true) :
    decodeValV2 .little uint (scalar n) = .ok (some (usize n)) := by
  let ⟨bs,enc,_,dec⟩ := decodeValV2_encodeValV2_int h
  have same : encodeValV2 .little uint (usize n) = .ok bs := enc
  rw [encNum h] at same
  cases same
  exact dec

theorem encWidth (h : checkValV2 (optWidth w) widthTy = true) :
    encodeValV2 .little widthTy (optWidth w) = .ok (width w) := by
  cases w with
  | none => rfl
  | some x =>
    change (if !checkValV2 (optWidth (some x)) widthTy then Except.error FaultKind.unsupported
      else match encodeValV2 .little uint (usize x) with
        | .error k => Except.error k
        | .ok bs => Except.ok (rawWord 1 ++ bs)) = _
    rw [h,encNum (n := x) h]
    rfl

theorem decWidth (h : checkValV2 (optWidth w) widthTy = true) :
    decodeValV2 .little widthTy (width w) = .ok (some (optWidth w)) := by
  cases w with
  | none => rfl
  | some x =>
    exact decode_some_int .isize false (usize x) (scalar x) rfl (decNum h)

theorem encSlice (h : checkValV2 (.slicePtr p len) slice = true) :
    encodeValV2 .little slice (.slicePtr p len) = .ok (widePtr p len) := by
  change (if !checkValV2 (.slicePtr p len) slice then Except.error FaultKind.unsupported
    else Except.ok (widePtr p len)) = _
  rw [h]
  rfl

private theorem prov (id : Nat) (xs : List UInt8) :
    provMatch (some id) (xs.map (fun b => AllocByte.init b (some id))) = some (some id) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change provMatch (if Nat.beq id id then some id else none)
      (xs.map (fun b => AllocByte.init b (some id))) = _
    rw [Nat.beq_refl]
    exact ih

private theorem roundtrip (x : UInt64) :
    UInt64.ofNat (decodeUInt .little (encodeUInt .little 8 x.toNat)) = x := by
  rw [LeBytesBridge.decodeUInt_encodeUInt]
  change UInt64.ofNat (x.toNat % Nat.pow 2 64) = x
  rw [Nat.mod_eq_of_lt (u64_toNat_lt x)]
  exact u64_eq_of_toNat_eq (u64_toNat_ofNat_of_lt (u64_toNat_lt x))

theorem decSlice (id : Nat) (off len : UInt64) :
    let p : PtrVal := ⟨some id,off,.isize⟩
    decodeValV2 .little slice (widePtr p len) = .ok (some (.slicePtr p len)) := by
  have uniform : readPtrProv? (rawWord off.toNat (some id)) = some (some id) :=
    prov id (leBytesOfNat 7 (Nat.div off.toNat 256))
  change (match readPtrProv? (rawWord off.toNat (some id)) with
    | some provenance => Except.ok (some (Val.slicePtr
        ⟨provenance,UInt64.ofNat (decodeUInt .little (encodeUInt .little 8 off.toNat)),.isize⟩
        (UInt64.ofNat (decodeUInt .little (encodeUInt .little 8 len.toNat)))))
    | none => Except.ok none) = _
  rw [uniform]
  dsimp only
  rw [roundtrip,roundtrip]

end Insert.Codec
