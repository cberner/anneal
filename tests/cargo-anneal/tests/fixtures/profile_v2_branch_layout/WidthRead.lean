-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CountSpec
import PageInputProofs
import Anneal.MirSymExec.V2.Program.Tags

namespace WidthRead
open Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.MirSymExec.V2.ProgramExec

private theorem someBytes {k : Nat} (fits : PageInput.fits (some k)) :
    let usize := MirTy.int .isize false
    ∃ bytes, encodeValV2 profileV2TargetEndian (.option usize)
        (PageInput.width (some k)) = .ok (someTag .isize ++ bytes) ∧
      bytes.length = 8 ∧ tbBytesHaveNoProv bytes = true ∧
      decodeValV2 profileV2TargetEndian usize bytes =
        .ok (some (Spec.word k)) := by
  intro usize
  have opt := PageInput.width_ok fits
  have int : checkValV2 (Spec.word k) (.int .isize false) = true := opt
  let ⟨bytes, enc, size, dec⟩ :=
    Anneal.MirSymExec.V2.decodeValV2_encodeValV2_int int
  change encodeValV2 profileV2TargetEndian usize (Spec.word k) =
    .ok bytes at enc
  refine ⟨bytes, ?_, size, ?_, dec⟩
  · change (if !checkValV2 (PageInput.width (some k)) (.option usize) then
      Except.error FaultKind.unsupported
    else match encodeValV2 profileV2TargetEndian usize (Spec.word k) with
      | .error e => .error e
      | .ok payload => .ok (someTag .isize ++ payload)) = _
    rw [opt, enc]
    rfl
  · have raw : checkVal (Spec.word k) usize = true := int
    change (if !checkValV2 (Spec.word k) usize then
      Except.error FaultKind.unsupported
    else if !checkVal (Spec.word k) usize then .error .unsupported
    else .ok ((encodeUInt profileV2TargetEndian 8
      (BitVec.ofNat 128 k).toNat).map (fun b => AllocByte.init b none))) =
      .ok bytes at enc
    rw [int, raw] at enc
    rw [← Except.ok.inj enc]
    rfl

private theorem optionBytes {w : Option Nat} {bs : List AllocByte}
    (fits : PageInput.fits w)
    (enc : encodeValV2 profileV2TargetEndian (.option (.int .isize false))
      (PageInput.width w) = .ok bs) :
    bs.take 8 = (encodeUInt profileV2TargetEndian 8 w.isSome.toNat).map
        (fun b => AllocByte.init b none) ∧
    decodeValV2 profileV2TargetEndian (.option (.int .isize false)) bs =
      .ok (some (PageInput.width w)) := by
  cases w with
  | none =>
    have eq : bs = (encodeUInt profileV2TargetEndian 8 0).map
        (fun b => AllocByte.init b none) ++ List.replicate 8 .uninit :=
      Except.ok.inj enc.symm
    rw [eq]
    exact ⟨rfl, rfl⟩
  | some k =>
    let ⟨bytes, eq, size, _, hd⟩ := someBytes fits
    rw [← Except.ok.inj (eq.symm.trans enc)]
    exact ⟨rfl, decode_some_int .isize false _ bytes size hd⟩

private theorem offset {off : Nat} (field : off = 0 ∨ off = 16) :
    (UInt64.ofNat off).toNat = off := by
  cases field <;> subst off <;> rfl

-- The payload and the full option end at the same byte. Their bounds
-- checks coincide, but each load checks alignment at its own start.
private theorem fieldChecks {bs : List AllocByte} {off : Nat}
    (len : bs.length = 56) (field : off = 0 ∨ off = 16) :
    let a : Allocation := ⟨2, 3, .shared, bs, true⟩
    isInBounds a off 16 = true ∧ isAligned a off 3 = true ∧
    isAligned a (off + 8) 3 = true := by
  intro a
  change Nat.ble (off + 16) bs.length = true ∧ _
  rw [len]
  cases field <;> subst off <;> exact ⟨rfl, rfl, rfl⟩

/-- Both discriminant reads and downcasts fetch the full option.
Only the first eight bytes hold the tag, even when the payload is absent. -/
theorem readWidth (xs : Spec.Bytes) (bs : List AllocByte)
    (len : bs.length = 56) (w : Option Nat) (fits : PageInput.fits w)
    (off : Nat) (field : off = 0 ∨ off = 16)
    (enc : encodeValV2 profileV2TargetEndian (.option (.int .isize false))
      (PageInput.width w) = .ok ((bs.drop off).take 16)) :
    let m := entryMemoryWithCaller (Count.receiver xs bs).callerMem
    let p : PtrVal := ⟨some 2, UInt64.ofNat off, .isize⟩
    let usize := MirTy.int .isize false
    readBytes m ⟨2, off⟩ 16 3 = .ok ((bs.drop off).take 16) ∧
    ((bs.drop off).take 16).take 8 =
      (encodeUInt profileV2TargetEndian 8 w.isSome.toNat).map
        (fun b => AllocByte.init b none) ∧
    refValidInMem m .shared (.option usize) (.ptr p) = .ok () ∧
    loadIndirectV2 m (.option usize) ⟨2, off⟩ =
      .ok (some (PageInput.width w)) := by
  intro m p usize
  let a : Allocation := ⟨2, 3, .shared, bs, true⟩
  have pos : p.offsetBytes.toNat = off := offset field
  let ⟨bounds, align, _⟩ := fieldChecks len field
  have read : readBytes m ⟨2, off⟩ 16 3 = .ok ((bs.drop off).take 16) :=
    readBytes_ok_of_alloc (a := a) rfl rfl bounds align
  let ⟨tag, dec⟩ := optionBytes fits enc
  refine ⟨read, tag, ?_, ?_⟩
  · change (if !true || !isInBounds a p.offsetBytes.toNat 16 ||
        !isAligned a p.offsetBytes.toNat 3 then Except.error FaultKind.undefined
      else tbDecodeOwnedValid m false [2] (.option usize)
        ((bs.drop p.offsetBytes.toNat).take 16)) = _
    unfold tbDecodeOwnedValid
    rw [pos, bounds, align, dec]
    cases w <;> rfl
  · simp only [loadIndirectV2,
      show layoutOfTyV2 (.option usize) = some ⟨16, 3⟩ from rfl, read]
    exact dec

/-- The shared reference to either width is valid. Its tag carries no
provenance, and testing it for absence preserves the receiver memory. -/
theorem isNone (xs : Spec.Bytes) (bs : List AllocByte)
    (len : bs.length = 56) (w : Option Nat) (fits : PageInput.fits w)
    (off : Nat) (field : off = 0 ∨ off = 16)
    (enc : encodeValV2 profileV2TargetEndian (.option (.int .isize false))
      (PageInput.width w) = .ok ((bs.drop off).take 16)) :
    let m := entryMemoryWithCaller (Count.receiver xs bs).callerMem
    let p : PtrVal := ⟨some 2, UInt64.ofNat off, .isize⟩
    let usize := MirTy.int .isize false
    refValidInMemTb m .shared (.option usize) (.ptr p) {} none [] = .ok () ∧
    (∀ a, findAllocation 2 m.allocations = some a →
      tbBytesHaveNoProv ((a.bytes.drop p.offsetBytes.toNat).take 8) = true) ∧
    execCoreCallOpWithMemOutcome m (.optionIsNone usize)
      [(.ref .shared (.option usize), .ptr p)] .bool =
      .ok (.bool w.isNone) m := by
  intro m p usize
  have pos : p.offsetBytes.toNat = off := offset field
  let ⟨_, tag, valid, load⟩ := readWidth xs bs len w fits off field enc
  refine ⟨valid, ?_, ?_⟩
  · intro a found
    change some (Allocation.mk 2 3 .shared bs true) = some a at found
    cases found
    change tbBytesHaveNoProv ((bs.drop p.offsetBytes.toNat).take 8) = true
    rw [pos, ← V2Memory.Internal.list_take_take_le 8 16 _ (by decide), tag]
    rfl
  · have got : loadOptionRefV2 m .shared usize p = .ok (w.map Spec.word) := by
      change (match refValidInMem m .shared (.option usize) (.ptr p) with
        | .error k => Except.error k
        | .ok () =>
          match loadIndirectV2 m (.option usize) ⟨2, p.offsetBytes.toNat⟩ with
          | .error k => .error k
          | .ok (some (.optionVal v)) => .ok v
          | .ok _ => .error .undefined) = _
      rw [valid, pos, load]
      rfl
    have h := option_isNone got rfl
    cases w <;> exact h

/-- After a downcast to `Some`, the eight bytes following the tag carry
no provenance and decode to the stored width. -/
theorem payload (xs : Spec.Bytes) (bs : List AllocByte)
    (len : bs.length = 56) (k : Nat) (fits : PageInput.fits (some k))
    (off : Nat) (field : off = 0 ∨ off = 16)
    (enc : encodeValV2 profileV2TargetEndian (.option (.int .isize false))
      (PageInput.width (some k)) = .ok ((bs.drop off).take 16)) :
    let m := entryMemoryWithCaller (Count.receiver xs bs).callerMem
    let usize := MirTy.int .isize false
    tbCheckMemProvOk m 2 (off + 8) 8 usize (Spec.word k) = true ∧
    loadIndirectV2 m usize ⟨2, off + 8⟩ = .ok (some (Spec.word k)) := by
  intro m usize
  let ⟨bytes, code, _, clean, dec⟩ := someBytes fits
  have part : (bs.drop (off + 8)).take 8 = bytes := by
    have eq := congrArg (List.drop 8) (Except.ok.inj (enc.symm.trans code))
    rw [V2Memory.Internal.list_take_drop,
      V2Memory.Internal.list_drop_drop] at eq
    exact eq
  constructor
  · change tbBytesHaveNoProv ((bs.drop (off + 8)).take 8) = true
    rw [part]
    exact clean
  · let a : Allocation := ⟨2, 3, .shared, bs, true⟩
    let ⟨bounds, _, align⟩ := fieldChecks len field
    have read : readBytes m ⟨2, off + 8⟩ 8 3 =
        .ok ((bs.drop (off + 8)).take 8) :=
      readBytes_ok_of_alloc (a := a) rfl rfl bounds align
    simp only [loadIndirectV2, show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl,
      read, part]
    exact dec

/-- The key and value widths are fields 1 and 2 of the captured receiver.
Copying either active payload preserves all locals and memory. -/
theorem downcast (xs : Spec.Bytes) (bs : List AllocByte)
    (len : bs.length = 56) (k : Nat) (fits : PageInput.fits (some k))
    (off : Nat) (field : off = 0 ∨ off = 16)
    (enc : encodeValV2 profileV2TargetEndian (.option (.int .isize false))
      (PageInput.width (some k)) = .ok ((bs.drop off).take 16)) :
    let m := entryMemoryWithCaller (Count.receiver xs bs).callerMem
    let usize := MirTy.int .isize false
    let i := if off = 0 then 1 else 2
    let path := [ProjectionElem.field i (.option usize),
      .downcast 1, .field 0 usize]
    projectMemoryPlaceV2 m 2 0 ReadMir.ty_2 [] path = .ok (usize, off + 8) ∧
    ∀ locals, readDerefProjectedV2 locals m true ReadMir.ty_2
        (.immediate (some (.ptr Count.ptr))) path =
      .ok (usize, some (Spec.word k), locals, m) := by
  intro m usize i path
  have whole := (readWidth xs bs len (some k) fits off field enc).2.2.2
  have load : loadIndirectV2 m usize ⟨2, off + 8⟩ = .ok (some (Spec.word k)) :=
    (payload xs bs len k fits off field enc).2
  have facts :
      projectMemoryLayoutV2 ReadMir.ty_2 [.field i (.option usize)] =
        .ok (.option usize, off) ∧
      downcastAlignAtV2 none ReadMir.ty_2 [.field i (.option usize)] = none ∧
      projectMemoryLayoutV2 ReadMir.ty_2 path = .error .unsupported ∧
      underAlignedPlaceAlignV2 (.rawPtr .shared ReadMir.ty_2)
        (.deref :: path) = none ∧
      Nat.blt (off + 8) (Nat.pow 2 64) = true := by
    unfold path i
    cases field with
    | inl h | inr h =>
      rw [h]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  let ⟨layout, aligned, dyn, natural, small⟩ := facts
  have proj : projectMemoryPlaceV2 m 2 0 ReadMir.ty_2 [] path =
      .ok (usize, off + 8) := by
    change projectMemoryPlaceAuxV2 m 2 0 none ReadMir.ty_2
      [.field i (.option usize)] [.downcast 1, .field 0 usize] = _
    rw [projectMemoryPlaceAuxV2, layout]
    dsimp only
    rw [aligned]
    dsimp only [loadOptAlignV2]
    rw [Nat.zero_add, whole]
    rfl
  refine ⟨proj, ?_⟩
  intro locals
  let a : Allocation := ⟨2, 3, .shared, bs, true⟩
  have room : isInBounds a 0 56 = true := by
    change Nat.ble 56 bs.length = true
    rw [len]
    rfl
  simp only [readDerefProjectedV2,
    show isUnsizedTy ReadMir.ty_2 = false from rfl,
    show layoutOfTyV2 ReadMir.ty_2 = some ⟨56, 3⟩ from rfl,
    show Count.ptr.allocId = some 2 from rfl,
    show Count.ptr.offsetBytes.toNat = 0 from rfl,
    dyn, proj, show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl,
    show findAllocation 2 m.allocations = some a from rfl,
    room, small, loadPlaceLeafAtV2, natural, load]
  rfl

end WidthRead
