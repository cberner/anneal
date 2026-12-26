-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafInputSpec
import LeafMir
import PageInputProofs
import SharedArith
import SharedUse
import Anneal.MirSymExec.V2.Program.Option
import Anneal.MirWp.LeBytesBridge
import Init.Data.List.TakeDrop
import Init.Data.UInt.Lemmas

namespace LeafRecord
open SharedHeap SharedUse Trusted.MirAst Trusted.MirSemantics
open LeafInput LeafMir LeafBuild Spec PageInput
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

private noncomputable def widthBytes : Option Nat → List AllocByte
  | none => wordBytes 0 ++ List.replicate 8 .uninit
  | some n => someTag .isize ++ wordBytes n

private theorem widthField {w : Option Nat} (hw : fits w) :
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

private noncomputable def sliceBytes (len : Nat) : List AllocByte :=
  (encodeUInt profileV2TargetEndian 8 0).map
    (fun b => AllocByte.init b base.allocId) ++ wordBytes len

private theorem sliceField {page : Bytes} (small : page.length < 2 ^ 63) :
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

private noncomputable def prefixBytes (kw vw : Option Nat) (len n k : Nat) :=
  widthBytes kw ++ widthBytes vw ++ sliceBytes len ++ wordBytes n ++ wordBytes k

private theorem widthLength (w : Option Nat) : (widthBytes w).length = 16 := by
  cases w <;> rfl

private theorem prefixLength (kw vw : Option Nat) (len n k : Nat) :
    (prefixBytes kw vw len n k).length = 64 := by
  simp only [prefixBytes, List.length_append, widthLength]
  rfl

private theorem fields (kw vw : Option Nat) (len n k i : Nat) :
    let bs := prefixBytes kw vw len n k ++ wordBytes i
    bs.length = 72 ∧
    (bs.drop 0).take 16 = widthBytes kw ∧
    (bs.drop 16).take 16 = widthBytes vw ∧
    (bs.drop 32).take 16 = sliceBytes len ∧
    (bs.drop 48).take 8 = wordBytes n ∧
    (bs.drop 56).take 8 = wordBytes k ∧
    (bs.drop 64).take 8 = wordBytes i := by
  intro bs
  let tail := sliceBytes len ++ (wordBytes n ++ (wordBytes k ++ wordBytes i))
  have start : bs = widthBytes kw ++ (widthBytes vw ++ tail) := by
    simp only [bs, prefixBytes, tail, List.append_assoc]
  have second : bs.drop 16 = widthBytes vw ++ tail := by
    rw [start, ← widthLength kw, List.drop_left]
  have rest : bs.drop 32 = tail := by
    change bs.drop (16 + 16) = _
    rw [← List.drop_drop, second, ← widthLength vw, List.drop_left]
  have atWord (off : Nat) : bs.drop (32 + off) = tail.drop off := by
    rw [← List.drop_drop, rest]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, prefixLength]
    rfl
  · rw [start, List.drop_zero, ← widthLength kw, List.take_left]
  · rw [second, ← widthLength vw, List.take_left]
  · rw [rest]
    rfl
  · rw [show 48 = 32 + 16 from rfl, atWord]
    rfl
  · rw [show 56 = 32 + 24 from rfl, atWord]
    rfl
  · rw [show 64 = 32 + 32 from rfl, atWord]
    rfl

-- The encoder visits the page first at byte 32. It fills the gap with
-- the two option fields before writing the three consecutive words.
private theorem encodeRecord {kw vw : Option Nat} {page : Bytes} {n k i : Nat}
    (hk : fits kw) (hv : fits vw) (small : page.length < 2 ^ 63)
    (hn : n < 2 ^ 64) (hb : k < 2 ^ 64) (hi : i < 2 ^ 64) :
    let v := Val.tuple [view page, width kw, width vw, word n, word k, word i]
    checkValV2 v ty_2 = true ∧
    encodeValV2 profileV2TargetEndian ty_2 v =
      .ok (prefixBytes kw vw page.length n k ++ wordBytes i) := by
  intro v
  have typed : checkValV2 v ty_2 = true := by
    change (true && (checkValV2 (width kw) opt &&
      (checkValV2 (width vw) opt && (checkValV2 (word n) usize &&
      (checkValV2 (word k) usize && (checkValV2 (word i) usize &&
        true)))))) = true
    rw [width_ok hk, width_ok hv, SharedArith.word_ok hn,
      SharedArith.word_ok hb, SharedArith.word_ok hi]
    rfl
  refine ⟨typed, ?_⟩
  let pad := fun m => List.replicate m AllocByte.uninit
  let a := widthBytes kw
  let b := widthBytes vw
  let p := sliceBytes page.length
  have la : a.length = 16 := widthLength kw
  have lb : b.length = 16 := widthLength vw
  have l48 : (a ++ b ++ p).length = 48 := by
    rw [List.length_append, List.length_append, la, lb]
    rfl
  have l56 : (a ++ b ++ p ++ wordBytes n).length = 56 := by
    rw [List.length_append, l48]
    rfl
  have l64 : (a ++ b ++ p ++ wordBytes n ++ wordBytes k).length = 64 :=
    prefixLength kw vw page.length n k
  have putData : overwriteBytesAt (pad 72) 32 p =
      some (pad 32 ++ (p ++ pad 24)) :=
    CountReceiver.putField (pad 32) (pad 16) (pad 24) p rfl rfl
  have putKey : overwriteBytesAt (pad 32 ++ (p ++ pad 24)) 0 a =
      some (a ++ (pad 16 ++ (p ++ pad 24))) :=
    CountReceiver.putField [] (pad 16) (pad 16 ++ (p ++ pad 24)) a rfl la
  have putValue :=
    CountReceiver.putField a (pad 16) (p ++ pad 24) b la lb
  have putCount : overwriteBytesAt (a ++ b ++ p ++ pad 24) 48 (wordBytes n) =
      some (a ++ b ++ p ++ (wordBytes n ++ pad 16)) :=
    CountReceiver.putField _ (pad 8) (pad 16) _ l48 rfl
  have putBudget : overwriteBytesAt (a ++ b ++ p ++ wordBytes n ++ pad 16) 56
      (wordBytes k) =
      some (a ++ b ++ p ++ wordBytes n ++ (wordBytes k ++ pad 8)) :=
    CountReceiver.putField _ (pad 8) (pad 8) _ l56 rfl
  have putWritten :=
    CountReceiver.putField _ (pad 8) [] (wordBytes i) l64 rfl
  dsimp only [a, b, p] at putData putKey putValue putCount putBudget putWritten
  simp only [List.append_assoc, List.append_nil]
    at putCount putBudget putWritten
  change (if !checkValV2 v ty_2 then Except.error FaultKind.unsupported
    else encodeStructFieldsV2 profileV2TargetEndian (pad 72)
      [32, 0, 16, 48, 56, 64] [slice, opt, opt, usize, usize, usize]
      [view page, width kw, width vw, word n, word k, word i]) = _
  rw [typed, ite_bool_false (b := !true) rfl]
  simp only [encodeStructFieldsV2, (sliceField small).1,
    (widthField hk).encoded, (widthField hv).encoded, (wordField hn).encoded,
    (wordField hb).encoded, (wordField hi).encoded, putData, putKey, putValue,
    putCount, putBudget, putWritten, prefixBytes, List.append_assoc]

/-- Field facts use the offsets of the captured struct. The slice points to
the page allocation. Only its address carries pointer provenance. -/
structure Stored (l : Layout) (s : LeafBuild.State) (bs : List AllocByte) :
    Prop where
  keyFits : fits l.config.keyWidth
  valueFits : fits l.config.valueWidth
  narrow : l.count < 65536
  bound : s.written ≤ l.count
  budget : l.keyBytes < 2 ^ 64
  small : s.page.length < 2 ^ 63
  length : bs.length = 72
  checked : checkValV2 (record l s) ty_2 = true
  encoded : encodeValV2 profileV2TargetEndian ty_2 (record l s) = .ok bs
  decoded : decodeValV2 profileV2TargetEndian ty_2 bs = .ok (some (record l s))
  key : Plain opt (width l.config.keyWidth) ((bs.drop 0).take 16)
  value : Plain opt (width l.config.valueWidth) ((bs.drop 16).take 16)
  dataEncoded : encodeValV2 profileV2TargetEndian
    (.ref .mut (.slice (.int .i8 false))) (view s.page) =
      .ok ((bs.drop 32).take 16)
  data : decodeValV2 profileV2TargetEndian
    (.ref .mut (.slice (.int .i8 false))) ((bs.drop 32).take 16) =
      .ok (some (view s.page))
  lengthClean : tbBytesHaveNoProv ((((bs.drop 32).take 16).drop 8).take 8) =
    true
  count : Plain usize (word l.count) ((bs.drop 48).take 8)
  keyBytes : Plain usize (word l.keyBytes) ((bs.drop 56).take 8)
  written : Plain usize (word s.written) ((bs.drop 64).take 8)

private theorem pack (l : Layout) (s : LeafBuild.State)
    (hk : fits l.config.keyWidth) (hv : fits l.config.valueWidth)
    (narrow : l.count < 65536) (bound : s.written ≤ l.count)
    (budget : l.keyBytes < 2 ^ 64) (small : s.page.length < 2 ^ 63) :
    Stored l s (prefixBytes l.config.keyWidth l.config.valueWidth
      s.page.length l.count l.keyBytes ++ wordBytes s.written) := by
  have count : l.count < 2 ^ 64 := Nat.lt_trans narrow (by decide)
  have written := Nat.lt_of_le_of_lt bound count
  let ⟨ok, enc⟩ := encodeRecord hk hv small count budget written
  let bs := prefixBytes l.config.keyWidth l.config.valueWidth
    s.page.length l.count l.keyBytes ++ wordBytes s.written
  let ⟨len, key, value, data, atCount, atBudget, atWritten⟩ :=
    fields l.config.keyWidth l.config.valueWidth s.page.length l.count
      l.keyBytes s.written
  let ⟨es, ds⟩ := sliceField small
  refine ⟨hk, hv, narrow, bound, budget, small, len, ok, enc, ?_,
    by rw [key]; exact widthField hk,
    by rw [value]; exact widthField hv,
    by rw [data]; exact es,
    by rw [data]; exact ds,
    by rw [data]; rfl,
    by rw [atCount]; exact wordField count,
    by rw [atBudget]; exact wordField budget,
    by rw [atWritten]; exact wordField written⟩
  change (if !Nat.beq bs.length 72 then Except.error FaultKind.unsupported
    else match decodeStructFieldsV2 profileV2TargetEndian bs
        [32, 0, 16, 48, 56, 64] [slice, opt, opt, usize, usize, usize] with
      | .error k => .error k
      | .ok none => .ok none
      | .ok (some vs) => .ok (some (Val.tuple vs))) = _
  rw [len, ite_bool_false (b := !Nat.beq 72 72) rfl]
  simp only [bs, decodeStructFieldsV2,
    show layoutOfTyV2 slice = some ⟨16, 3⟩ from rfl,
    show layoutOfTyV2 opt = some ⟨16, 3⟩ from rfl,
    show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl,
    key, value, data, atCount, atBudget, atWritten, ds,
    (widthField hk).decoded, (widthField hv).decoded, (wordField count).decoded,
    (wordField budget).decoded, (wordField written).decoded, record]

theorem materialize (l : Layout) (s : LeafBuild.State)
    (hk : fits l.config.keyWidth) (hv : fits l.config.valueWidth)
    (narrow : l.count < 65536) (bound : s.written ≤ l.count)
    (budget : l.keyBytes < 2 ^ 64) (small : s.page.length < 2 ^ 63) :
    ∃ bs, encodeValV2 profileV2TargetEndian ty_2 (record l s) = .ok bs ∧
      Stored l s bs := by
  have h := pack l s hk hv narrow bound budget small
  exact ⟨_, h.encoded, h⟩

variable {l : Layout} {s : LeafBuild.State} {bs : List AllocByte}

/-- The receiver stores only the address and length of the page. Page writes
that preserve its length leave all bytes preceding `written` unchanged. -/
theorem Stored.update (h : Stored l s bs) (s' : LeafBuild.State)
    (same : s'.page.length = s.page.length) (bound : s'.written ≤ l.count) :
    Stored l s' (bs.take 64 ++ wordBytes s'.written) := by
  have old := pack l s h.keyFits h.valueFits h.narrow h.bound h.budget h.small
  have next := pack l s' h.keyFits h.valueFits h.narrow bound h.budget
    (by rw [same]; exact h.small)
  have size := prefixLength l.config.keyWidth l.config.valueWidth
    s.page.length l.count l.keyBytes
  rw [same] at next
  rw [Except.ok.inj (h.encoded.symm.trans old.encoded), ← size, List.take_left]
  exact next

theorem Stored.frame (h : Stored l s bs) (s' : LeafBuild.State)
    (same : s'.page.length = s.page.length) (bound : s'.written ≤ l.count) :
    encodeValV2 profileV2TargetEndian ty_2 (record l s') =
      .ok (bs.take 64 ++ wordBytes s'.written) :=
  (h.update s' same bound).encoded

/-- A store to field 5 replaces exactly the suffix in `Stored.frame`.
The caller handles the Tree Borrows access to the receiver separately. -/
theorem Stored.storeWritten (h : Stored l s bs) {m : MemoryState} {i : Nat}
    (found : findAllocation 2 m.allocations = some ⟨2, 3, .mut, bs, true⟩)
    (bound : i ≤ l.count) :
    storeIndirectV2 m usize ⟨2, 64⟩ (word i) =
      .ok { m with
        allocations := replaceAllocation
          ⟨2, 3, .mut, bs.take 64 ++ wordBytes i, true⟩ m.allocations } := by
  have fit : i < 2 ^ 64 :=
    Nat.lt_of_le_of_lt bound (Nat.lt_trans h.narrow (by decide))
  simp only [storeIndirectV2, show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl,
    (wordField fit).encoded, writeBytes, found, isInBounds, h.length,
    show (wordBytes i).length = 8 from rfl, show 64 + 8 = 72 from rfl,
    List.drop_of_length_le (Nat.le_of_eq h.length), List.append_nil]
  rfl

private theorem widthProv {w : Option Nat} {data : List AllocByte}
    (h : Plain opt (width w) data) :
    tbValBytesProvOk data (width w) opt = true := by
  cases w <;> exact h.clean

theorem Stored.provenance (h : Stored l s bs) :
    tbValBytesProvOk bs (record l s) ty_2 = true := by
  change (tbBytesHaveNoProv ((((bs.drop 32).take 16).drop 8).take 8) &&
    (tbValBytesProvOk ((bs.drop 0).take 16) (width l.config.keyWidth) opt &&
    (tbValBytesProvOk ((bs.drop 16).take 16) (width l.config.valueWidth) opt &&
    (tbBytesHaveNoProv ((bs.drop 48).take 8) &&
    (tbBytesHaveNoProv ((bs.drop 56).take 8) &&
    (tbBytesHaveNoProv ((bs.drop 64).take 8) && true)))))) = true
  rw [h.lengthClean, widthProv h.key, widthProv h.value, h.count.clean,
    h.keyBytes.clean, h.written.clean]
  rfl

end LeafRecord
