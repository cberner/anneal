-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafInputSpec
import PageInputProofs
import SharedArith
import SharedUse
import Anneal.MirSymExec.V2.Program.Option
import Anneal.MirWp.LeBytesBridge
import Init.Data.List.TakeDrop
import Init.Data.UInt.Lemmas

namespace LeafRecord
open SharedHeap SharedUse Trusted.MirAst Trusted.MirSemantics
open LeafInput LeafBuild Spec PageInput
open Anneal.MirSymExec.V2.ProgramExec Anneal.MirWp.LeBytesBridge
open Anneal.InitLemmas Anneal.MirWp

private abbrev slice := MirTy.ref .mut (.slice (.int .i8 false))

/-- The builder uses full pointer-sized words, even for the page's u16 count. -/
noncomputable def wordBytes (n : Nat) : List AllocByte :=
  (encodeUInt profileV2TargetEndian 8 n).map (fun b => AllocByte.init b none)

structure Plain (ty : MirTy) (v : Val) (bs : List AllocByte) : Prop where
  encoded : encodeValV2 profileV2TargetEndian ty v = .ok bs
  decoded : decodeValV2 profileV2TargetEndian ty bs = .ok (some v)
  clean : tbBytesHaveNoProv bs = true

theorem wordField {n : Nat} (bound : n < 2 ^ 64) :
    Plain usize (word n) (wordBytes n) := by
  have ok := SharedArith.word_ok bound
  have eq : encodeValV2 profileV2TargetEndian usize (word n) =
      .ok (wordBytes n) := by
    change (if !checkValV2 (word n) usize then
      Except.error FaultKind.unsupported
      else encodeVal profileV2TargetEndian usize (word n)) = _
    unfold encodeVal
    rw [ok, show checkVal (word n) usize = true from ok]
    change Except.ok ((encodeUInt profileV2TargetEndian 8
      (BitVec.ofNat 128 n).toNat).map (fun b => AllocByte.init b none)) = _
    rw [bv_toNat_ofNat_of_lt (Nat.lt_trans bound (by decide))]
    rfl
  let ⟨bs, enc, _, dec⟩ := Anneal.MirSymExec.V2.decodeValV2_encodeValV2_int ok
  refine ⟨eq, ?_, rfl⟩
  rw [Except.ok.inj (eq.symm.trans enc)]
  exact dec

noncomputable def widthBytes : Option Nat → List AllocByte
  | none => wordBytes 0 ++ List.replicate 8 .uninit
  | some n => someTag .isize ++ wordBytes n

theorem widthField {w : Option Nat} (hw : fits w) :
    Plain opt (width w) (widthBytes w) := by
  have eq : encodeValV2 profileV2TargetEndian opt (width w) =
      .ok (widthBytes w) := by
    cases w with
    | none => rfl
    | some n =>
      change (if !checkValV2 (width (some n)) opt then
        Except.error FaultKind.unsupported
      else match encodeValV2 profileV2TargetEndian usize (word n) with
        | .error k => .error k
        | .ok bytes => .ok (someTag .isize ++ bytes)) = _
      rw [width_ok hw, (wordField (hw n rfl)).encoded]
      rfl
  let ⟨bs, enc, _, dec⟩ :=
    (readable_int_option .isize false (w.map word) (width_ok hw)).1.2.2
  refine ⟨eq, ?_, by cases w <;> rfl⟩
  rw [Except.ok.inj (eq.symm.trans enc)]
  exact dec

-- MIR fetches the whole option to check its tag. The payload can be
-- uninitialized for `None`, so the downcast requires a `Some` tag.
theorem Plain.tag {w : Option Nat} {bs : List AllocByte}
    (h : Plain opt (width w) bs) (hw : fits w) :
    bs.take 8 = wordBytes w.isSome.toNat := by
  rw [Except.ok.inj (h.encoded.symm.trans (widthField hw).encoded)]
  cases w <;> rfl

theorem Plain.payload {w : Option Nat} {bs : List AllocByte} {off n : Nat}
    (h : Plain opt (width w) ((bs.drop off).take 16))
    (hw : fits w) (present : w = some n) :
    Plain usize (word n) ((bs.drop (off + 8)).take 8) := by
  subst w
  have eq := Except.ok.inj (h.encoded.symm.trans (widthField hw).encoded)
  have part : (bs.drop (off + 8)).take 8 = wordBytes n := by
    have bytes := congrArg (List.drop 8) eq
    rw [V2Memory.Internal.list_take_drop,
      V2Memory.Internal.list_drop_drop] at bytes
    exact bytes
  rw [part]
  exact wordField (hw n rfl)

noncomputable def sliceBytes (len : Nat) : List AllocByte :=
  (encodeUInt profileV2TargetEndian 8 0).map
    (fun b => AllocByte.init b base.allocId) ++ wordBytes len

theorem sliceField {page : Bytes} (small : page.length < 2 ^ 63) :
    encodeValV2 profileV2TargetEndian slice (view page) =
      .ok (sliceBytes page.length) ∧
    decodeValV2 profileV2TargetEndian slice (sliceBytes page.length) =
      .ok (some (view page)) := by
  have fit : page.length < Nat.pow 2 (8 * 8) :=
    Nat.lt_trans small (by decide)
  constructor
  · change Except.ok (sliceBytes (UInt64.ofNat page.length).toNat) = _
    rw [toNat_uint64_ofNat_lt fit]
  · change Except.ok (some (Val.slicePtr base (UInt64.ofNat
      (decodeUInt profileV2TargetEndian
        (encodeUInt profileV2TargetEndian 8 page.length))))) = _
    rw [decodeUInt_encodeUInt, nat_mod_eq_of_lt fit]
    rfl

theorem widthLength (w : Option Nat) : (widthBytes w).length = 16 := by
  cases w <;> rfl

theorem widthProv {w : Option Nat} {data : List AllocByte}
    (h : Plain opt (width w) data) :
    tbValBytesProvOk data (width w) opt = true := by
  cases w <;> exact h.clean

end LeafRecord

namespace PageInput
open Spec

theorem fit_column {xs : List Bytes} {w : Option Nat} {pos : Nat}
    (nonempty : xs ≠ []) (column : fitsColumn w pos xs)
    (small : xs.flatten.length < 18446744073709551616) : fits w := by
  intro n eq
  subst w
  cases xs with
  | nil => exact False.elim (nonempty rfl)
  | cons x xs =>
    have len := column x (.head _)
    rw [List.flatten_cons, List.length_append, len] at small
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small

end PageInput
