-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafArray

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured


open Anneal.MirWp.V2Memory.Internal

abbrev arrayTy : MirTy := .array byte 4
abbrev arrayBytes (xs : Bytes) : Val := .array (xs.map byteValue)
abbrev arrayResult (xs : Bytes) : Val := .adtVal 0 (.tuple [arrayBytes xs])
abbrev arrayError : MirTy := .struct_ ⟨393267476, 0, 0, [0]⟩ [.unit]
abbrev word32Ty : MirTy := .int .i32 false
abbrev word32 (xs : Bytes) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 (wordValue xs)⟩

private theorem decodeByte (x : UInt8) :
    decodeValV2 .little byte [.init x none] = .ok (some (byteValue x)) ∧
    checkValV2 (byteValue x) byte = true := by
  let b := BitVec.ofNat 128 x.toNat
  have fit : b.toNat < intWidthModulus .i8 := by
    unfold b
    rw [bv_toNat_ofNat_of_lt (Nat.lt_trans (u8_toNat_lt x)
      (by decide : Nat.pow 2 8 < Nat.pow 2 128))]
    exact u8_toNat_lt x
  refine ⟨?_, checkVal_scalar_of_toNat_lt fit⟩
  change decodeVal .little (.int .i8 false) [.init x none] = _
  unfold decodeVal
  dsimp only [layoutOfTy]
  rw [ite_bool_false (show (!Nat.beq ([AllocByte.init x none].length) (intLayout .i8).size) = false from rfl),
    ite_bool_false (show Nat.beq (intLayout .i8).size 0 = false from rfl),
    show initBytes? [.init x none] = some [x] from rfl]
  dsimp only [evalConstLit]
  rw [show decodeUInt .little [x] = x.toNat from Nat.add_zero _]
  have same : (b != b) = false := by
    change (!(b == b)) = false
    rw [beq_self_eq_true]
    rfl
  rw [truncateBits_of_toNat_lt fit, ite_bool_false same]
  rfl

private theorem decodeBytes (xs : Bytes) :
    decodeFixedChunks 1 (decodeValV2 .little byte) xs.length
      (xs.map (fun b => .init b none)) = .ok (some (xs.map byteValue)) ∧
    checkValUniformV2 (fun v => checkValV2 v byte) (xs.map byteValue) = true ∧
    (xs.map byteValue).length = xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    let ⟨found, check⟩ := decodeByte x
    refine ⟨?_, ?_, congrArg Nat.succ ih.2.2⟩
    · dsimp only [List.length, decodeFixedChunks, List.take, List.drop, List.map]
      rw [found, ih.1]
    · dsimp only [List.map, checkValUniformV2]
      rw [check, ih.2.1]
      rfl


namespace ByteArray

abbrev chunk (n : Nat) := MirTy.array byte n

/-- The Result layouts used for byte-slice conversion have different
nominal identifiers. Only the types of the two payloads matter here. -/
structure Format (n : Nat) (result : MirTy) : Prop where
  width : n = 4 ∨ n = 8 ∨ n = 2
  shape : ∃ l ok err, result = .adtEnum l
    [.struct_ ok [chunk n],.struct_ err [arrayError]]

variable {n : Nat} {result : MirTy}

theorem valid {xs : Bytes} (size : xs.length = n) :
    checkValV2 (arrayBytes xs) (chunk n) = true := by
  change (Nat.beq (xs.map byteValue).length n &&
    checkValUniformV2 (fun v => checkValV2 v byte) (xs.map byteValue)) = true
  let facts := decodeBytes xs
  rw [facts.2.1, facts.2.2, size, nat_beq_refl]
  rfl

theorem validResult (fmt : Format n result) {xs : Bytes} (size : xs.length = n) :
    checkValV2 (arrayResult xs) result = true := by
  let ⟨_,_,_,eq⟩ := fmt.shape
  rw [eq]
  change (checkValV2 (arrayBytes xs) (chunk n) && true) = true
  rw [valid size]
  rfl

private theorem readArray (fmt : Format n result) {m : MemoryState} {p : PtrVal} {len : UInt64} {xs : Bytes}
    (plain : PlainSlice m (p,len) xs) (size : xs.length = n) :
    ∃ aid, p.allocId = some aid ∧
      loadIndirectV2 m (chunk n) ⟨aid, p.offsetBytes.toNat⟩ = .ok (some (arrayBytes xs)) := by
  let ⟨_, _, empty, backed⟩ := sliceFromRawPartsCheck_u8_inv
    (sliceCheck_of_refValidInMem plain.valid)
  have width : len.toNat = n := plain.size.trans size
  cases id : p.allocId with
  | none => exact False.elim (by cases fmt.width with
      | inl e => cases (empty id).2.symm.trans (width.trans e)
      | inr e => cases e with
        | inl w => cases (empty id).2.symm.trans (width.trans w)
        | inr w => cases (empty id).2.symm.trans (width.trans w))
  | some aid =>
    let ⟨a, found, live, bound, _, _⟩ := backed aid id
    have data := plain.contents aid a id found
    change (a.bytes.drop p.offsetBytes.toNat).take len.toNat = _ at data
    rw [width] at bound data
    have valid := readBytes_ok_of_alloc (m := m) (place := ⟨aid, p.offsetBytes.toNat⟩) (size := n)
      found live (nat_ble_true bound) (isAligned_zero a p.offsetBytes.toNat)
    refine ⟨aid, rfl, ?_⟩
    unfold loadIndirectV2
    have layout : layoutOfTyV2 (chunk n) = some ⟨n,0⟩ := by
      cases fmt.width with
      | inl e => rw [e]; rfl
      | inr e => cases e with
        | inl w => rw [w]; rfl
        | inr w => rw [w]; rfl
    rw [layout]
    dsimp only
    rw [valid]
    let bs := (a.bytes.drop p.offsetBytes.toNat).take n
    change (if !Nat.beq bs.length (n*1) then Except.error FaultKind.unsupported
      else match decodeFixedChunks 1 (decodeValV2 .little byte) n bs with
        | .error k => .error k
        | .ok none => .ok none
        | .ok (some vs) => .ok (some (Val.array vs))) = _
    have loaded := (decodeBytes xs).1
    rw [size] at loaded
    unfold bs
    rw [list_drop_take_len _ _ _ bound, Nat.mul_one, nat_beq_refl, data, loaded]
    rfl

private theorem intoArray (fmt : Format n result) {m : MemoryState} {p : PtrVal} {len : UInt64} {xs : Bytes}
    (plain : PlainSlice m (p,len) xs) (size : xs.length = n) :
    execSliceToArrayCall m (.arrayTryFromSlice byte n)
      [(slice,.slicePtr p len)] result = .ok (arrayResult xs) m := by
  let ⟨aid,hp,loaded⟩ := readArray fmt plain size
  have width : len.toNat = n := plain.size.trans size
  have precheck : sliceChunkPrecheckV2 m byte n p len = .ok 1 := by
    have normal : sliceChunkPrecheckV2 m byte n p len = (match refValidInMem m .shared bytes (.slicePtr p len) with
      | .error k => Except.error k | .ok () => .ok 1) := by
      cases fmt.width with
      | inl e => rw [e]; rfl
      | inr e => cases e with
        | inl w => rw [w]; rfl
        | inr w => rw [w]; rfl
    rw [normal,show refValidInMem m .shared bytes (.slicePtr p len) = .ok () from plain.valid]
  let ⟨_,_,_,eq⟩ := fmt.shape
  rw [eq]
  dsimp only [execSliceToArrayCall]
  have dataOk : isSupportedV2DataTy (chunk n) = true := by
    cases fmt.width with
    | inl e => rw [e]; rfl
    | inr e => cases e with
      | inl w => rw [w]; rfl
      | inr w => rw [w]; rfl
  rw [nat_beq_refl, dataOk]
  change (match sliceChunkPrecheckV2 m byte n p len with
    | .error k => CoreCallOutcome.fault k
    | .ok _ =>
      if !Nat.beq len.toNat n then
        .ok (.adtVal 1 (.tuple [.tuple [.unit]])) m
      else
        let loaded :=
          match p.allocId with
          | none => decodeValV2 profileV2TargetEndian (chunk n) []
          | some aid => loadIndirectV2 m (chunk n) ⟨aid,p.offsetBytes.toNat⟩
        match loaded with
        | .error k => .fault k
        | .ok none => .fault .undefined
        | .ok (some arr) =>
          if !checkValV2 arr (chunk n) then .fault .undefined
          else .ok (.adtVal 0 (.tuple [arr])) m) = _
  rw [precheck, width, nat_beq_refl n, hp]
  dsimp only
  rw [loaded]
  dsimp only
  rw [valid size]
  rfl

private theorem readBytes (fmt : Format n result) {p : PtrVal} {len : UInt64} {s : StateTb} {t : TbTagVal} {xs : Bytes}
    (h : PlainSlice s.mem (p,len) xs) (tracked : Shared s bytes (.slicePtr p len) t)
    (size : xs.length = n) : ∃ u, tbReadIntegerBytes s p t n = .ok u ∧ Stable s u := by
  have width : len.toNat = n := h.size.trans size
  let ⟨u, accessed, pres⟩ := (byte_range tracked).read
    (start := p.offsetBytes.toNat) (width := n) (Nat.add_le_add_left (Nat.le_of_eq width.symm) _)
  let ⟨_, _, empty, backed⟩ := sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem h.valid)
  cases e : p.allocId with
  | none => exact False.elim (by cases fmt.width with
      | inl f => cases (empty e).2.symm.trans (width.trans f)
      | inr f => cases f with
        | inl w => cases (empty e).2.symm.trans (width.trans w)
        | inr w => cases (empty e).2.symm.trans (width.trans w))
  | some aid =>
    let ⟨a, found, _, _, _, _⟩ := backed aid e
    have plain : tbBytesHaveNoProv ((a.bytes.drop p.offsetBytes.toNat).take n) = true := by
      rw [← width, h.contents aid a e found]
      clear size h
      induction xs with
      | nil => rfl
      | cons _ _ ih => exact ih
    refine ⟨u, ?_, pres⟩
    unfold tbReadIntegerBytes
    dsimp only
    rw [accessed]
    dsimp only
    rw [e]
    dsimp only
    rw [pres.mem, found]
    dsimp only
    rw [plain]
    rfl

/-- Read the initialized, provenance-free bytes through a transient,
protected shared reborrow. Restore the caller's protector stack. -/
theorem from_slice (fmt : Format n result) {s : StateTb} {v : Val} {t : TbTagVal} {raw : Bytes}
    (page : View s v t raw) (below : Below s.nextFrameId s.tbState.frames)
    (size : raw.length = n) (dst : Nat) :
    ∃ z : StateTb, execCoreCallTb {} dst {} s (.arrayTryFromSlice byte n)
      [(slice,v)] [t] result [] = (.ok (arrayResult raw) z.mem,.none,z) ∧ Stable s z := by
  let ⟨p, len, shape, plain⟩ := page.data
  subst v
  have width : len.toNat = n := plain.size.trans size
  let ⟨u, child, start, prior, top, tracked⟩ := transient page.live below
  have data : PlainSlice u.mem (p,len) raw := by rw [prior.mem]; exact plain
  let ⟨r, touched, keep⟩ := readBytes fmt data tracked size
  have call := intoArray fmt (m := r.mem) (p := p) (len := len)
    (by rw [keep.mem]; exact data) size
  let ⟨z, close, final,_⟩ := endTransient (prior.trans keep.toPreserve) (keep.top top)
    (arrayResult raw) .none
  refine ⟨z, ?_, final⟩
  change (match tbBeginTransientSliceCall {} {} s slice (.slicePtr p len) t [] with
    | .error k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .ok (fid, st, tag) => tbEndTransientSliceCall fid (
      let readSt : Except FaultKind StateTb :=
        if Nat.beq len.toNat n && !Nat.beq n 0 then tbReadIntegerBytes st p tag (n*1)
        else .ok st
      match readSt with
      | .error k => (.fault k, .none, st)
      | .ok mid => (execSliceToArrayCall mid.mem (.arrayTryFromSlice byte n)
          [(slice,.slicePtr p len)] result, .none, mid))) = _
  rw [start]
  dsimp only
  have eq : (Nat.beq n n && !Nat.beq n 0) = true := by
    cases fmt.width with
    | inl e => rw [e]; rfl
    | inr e => cases e with
      | inl w => rw [w]; rfl
      | inr w => rw [w]; rfl
  rw [width,Nat.mul_one,ite_bool_true eq,touched]
  dsimp only
  rw [call]
  exact close

private theorem unwrapResult (fmt : Format n result) (m : MemoryState) {xs : List UInt8}
    (hc : checkValV2 (arrayBytes xs) (chunk n) = true) :
    execCoreCallOpWithMemOutcome m (.resultUnwrap (chunk n) arrayError) [(result, arrayResult xs)] (chunk n) =
      .ok (arrayBytes xs) m := by
  have refs : refsValidInMemArray m byte (xs.map byteValue) = true := by
    clear hc
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      dsimp only [List.map, refsValidInMemArray]
      rw [ih]
      rfl
  have hv : refsValidInMem m (chunk n) (arrayBytes xs) = true := refs
  have normal : execCoreCallOpWithMemOutcome m (.resultUnwrap (chunk n) arrayError)
      [(result,arrayResult xs)] (chunk n) =
      (if !checkValV2 (arrayBytes xs) (chunk n) || !refsValidInMem m (chunk n) (arrayBytes xs)
    then CoreCallOutcome.fault .undefined else .ok (arrayBytes xs) m) := by
    let ⟨_,_,_,eq⟩ := fmt.shape
    rw [eq]
    cases fmt.width with
    | inl e => rw [e]; rfl
    | inr e => cases e with
      | inl w => rw [w]; rfl
      | inr w => rw [w]; rfl
  rw [normal,hc,hv]
  rfl

theorem unwrap (fmt : Format n result) (s : StateTb) (dst : Nat) {xs : Bytes} (size : xs.length = n) :
    execCoreCallTb {} dst {} s (.resultUnwrap (chunk n) arrayError)
      [(result,arrayResult xs)] [.none] (chunk n) [] = (.ok (arrayBytes xs) s.mem,.none,s) := by
  change (match execCoreCallOpWithMemOutcome s.mem (.resultUnwrap (chunk n) arrayError)
      [(result,arrayResult xs)] (chunk n) with
    | .fault k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .panicked => (.panicked, .none, s)
    | .ok v m => (.ok v m, .none, {s with mem := m})) = _
  rw [unwrapResult fmt s.mem (valid size)]

end ByteArray


private theorem width4 : ByteArray.Format 4 arrayResultTy := by
  refine ⟨.inl rfl,_,_,_,rfl⟩

theorem arrayValid {xs : Bytes} (size : xs.length = 4) :
    checkValV2 (arrayBytes xs) arrayTy = true :=
  ByteArray.valid size

theorem arrayResultValid {xs : Bytes} (size : xs.length = 4) :
    checkValV2 (arrayResult xs) arrayResultTy = true :=
  ByteArray.validResult width4 size

theorem array_from_slice {s : StateTb} {v : Val} {t : TbTagVal} {raw : Bytes}
    (page : View s v t raw) (below : Below s.nextFrameId s.tbState.frames)
    (size : raw.length = 4) (dst : Nat) :
    ∃ z : StateTb, execCoreCallTb {} dst {} s (.arrayTryFromSlice byte 4)
      [(slice,v)] [t] arrayResultTy [] = (.ok (arrayResult raw) z.mem,.none,z) ∧ Stable s z :=
  ByteArray.from_slice width4 page below size dst

theorem array_unwrap (s : StateTb) (dst : Nat) {xs : Bytes} (size : xs.length = 4) :
    execCoreCallTb {} dst {} s (.resultUnwrap arrayTy arrayError)
      [(arrayResultTy,arrayResult xs)] [.none] arrayTy [] = (.ok (arrayBytes xs) s.mem,.none,s) :=
  ByteArray.unwrap width4 s dst size

theorem little_bound (xs : List UInt8) :
    wordValue xs < Nat.pow 256 xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    have byte : x.toNat < 256 := x.toBitVec.toFin.isLt
    have grow : Nat.pow 256 (xs.length + 1) = Nat.pow 256 xs.length * 256 :=
      Nat.pow_succ 256 xs.length
    change x.toNat + 256 * wordValue xs < Nat.pow 256 (xs.length + 1)
    rw [grow, Nat.mul_comm _ 256, Nat.add_comm]
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left byte _)
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ ih

private theorem word_bound {xs : List UInt8} (width : xs.length = 4) :
    wordValue xs < Nat.pow 2 32 := by
  have h := little_bound xs
  rw [width] at h
  exact h

theorem array_values (xs : List UInt8) :
    byteArrayVals? (xs.map byteValue) = some xs ∧ (xs.map byteValue).length = xs.length := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have bound := u8_toNat_lt x
    have toNat := bv_toNat_ofNat_of_lt (Nat.lt_trans bound
      (show Nat.pow 2 8 < Nat.pow 2 128 from by decide))
    have small : (BitVec.ofNat 128 x.toNat).toNat < Anneal.MirWp.intWidthModulus .i8 := by
      rw [toNat]
      exact bound
    have wf : ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 x.toNat⟩ = true := by
      unfold ScalarVal.wf
      dsimp only
      rw [Anneal.MirWp.truncateBits_of_toNat_lt small]
      exact beq_self_eq_true _
    have value : UInt8.ofNat x.toNat = x := u8_eq_of_toNat_eq (u8_toNat_ofNat_of_lt bound)
    refine ⟨?_, congrArg Nat.succ ih.2⟩
    change (if true && true && ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 x.toNat⟩ then
      match byteArrayVals? (xs.map byteValue) with
      | some bs => some (UInt8.ofNat (BitVec.ofNat 128 x.toNat).toNat :: bs)
      | none => none
      else none) = some (x :: xs)
    rw [wf, ih.1, toNat, value]
    rfl

theorem decode_le (xs : List UInt8) : natOfLeBytes xs = wordValue xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [natOfLeBytes, ih]
    rfl

private theorem exec_word {xs : List UInt8} (width : xs.length = 4) :
    execIntFromBytes .little .i32 false
      [(.array (.int .i8 false) 4, .array (xs.map byteValue))] (.int .i32 false) =
      .ok (word32 xs) := by
  have values := array_values xs
  have bound := word_bound width
  have toNat := bv_toNat_ofNat_of_lt (Nat.lt_trans bound
    (show Nat.pow 2 32 < Nat.pow 2 128 from by decide))
  have small : (BitVec.ofNat 128 (wordValue xs)).toNat <
      Anneal.MirWp.intWidthModulus .i32 := by rw [toNat]; exact bound
  dsimp only [execIntFromBytes]
  rw [values.1, values.2, width]
  dsimp only [decodeUInt]
  rw [decode_le, Anneal.MirWp.truncateBits_of_toNat_lt small]
  rfl

private theorem decode (m : MemoryState) {xs : List UInt8} (hl : xs.length = 4) :
    execCoreCallOpWithMemOutcome m (.intFromLeBytes .i32 false)
      [(arrayTy, arrayBytes xs)] (.int .i32 false) = .ok (word32 xs) m := by
  change (match execIntFromBytes .little .i32 false
      [(.array (.int .i8 false) 4, .array (xs.map byteValue))] (.int .i32 false) with
    | .ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) = _
  rw [exec_word hl]

theorem word32Valid {xs : List UInt8} (len : xs.length = 4) :
    checkValV2 (word32 xs) word32Ty = true := by
  have h := word_bound len
  have small := bv_toNat_ofNat_of_lt (Nat.lt_trans h
    (show Nat.pow 2 32 < Nat.pow 2 128 from by decide))
  apply checkVal_scalar_of_toNat_lt
  rw [small]
  exact h

private theorem widen {xs : List UInt8} (len : xs.length = 4) :
    evalIntToIntCast (word32 xs) uint = .ok (usize (wordValue xs)) ∧
    checkValV2 (usize (wordValue xs)) uint = true := by
  have h := word_bound len
  have hc : wordValue xs < intWidthModulus .isize :=
    Nat.lt_trans h (show Nat.pow 2 32 < Nat.pow 2 64 from by decide)
  have small := bv_toNat_ofNat_of_lt (Nat.lt_trans h
    (show Nat.pow 2 32 < Nat.pow 2 128 from by decide))
  refine ⟨?_, ?_⟩
  · unfold word32 uint
    rw [evalIntToIntCast_unsigned, small]
    rw [show Nat.mod (wordValue xs) (intWidthModulus .i32) = wordValue xs from Nat.mod_eq_of_lt
      (show wordValue xs < intWidthModulus .i32 from h),
      show Nat.mod (wordValue xs) (intWidthModulus .isize) = wordValue xs from Nat.mod_eq_of_lt hc]
  · apply checkVal_scalar_of_toNat_lt
    rw [small]
    exact hc

theorem int_from_array (s : StateTb) (dst : Nat) {xs : Bytes} (size : xs.length = 4) :
    execCoreCallTb {} dst {} s (.intFromLeBytes .i32 false)
      [(arrayTy,arrayBytes xs)] [.none] word32Ty [] = (.ok (word32 xs) s.mem,.none,s) := by
  change (match execCoreCallOpWithMemOutcome s.mem (.intFromLeBytes .i32 false)
      [(arrayTy,arrayBytes xs)] word32Ty with
    | .fault k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .panicked => (.panicked, .none, s)
    | .ok v m => (.ok v m, .none, {s with mem := m})) = _
  rw [decode s.mem size]

theorem widenWordValid {xs : Bytes} (size : xs.length = 4) :
    checkValV2 (usize (wordValue xs)) uint = true := (widen size).2

theorem cast_word {s : StateTb} {d : Nat} {tys : List MirTy}
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {op : Operand} {xs : Bytes}
    (arg : evalOperandToSlotTb tys ls ts s op = .ok (word32Ty, some (word32 xs), .none, ls', ts', s))
    (size : xs.length = 4) :
    evalRvalueTb {} (some d) tys ls ts s uint (.cast .intToInt op uint) [] =
      .ok (usize (wordValue xs), .none, ls', ts', s) := by
  dsimp only [evalRvalueTb]
  rw [arg]
  dsimp only
  rw [(widen size).1]
  rfl

end Search
