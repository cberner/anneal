-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReadMir
import CountSpec
import Anneal.MirWp.LeBytesBridge
import Anneal.MirWp.V2Memory.Refs

namespace CountLoad
open Spec ReadMir Trusted.MirAst Trusted.MirSemantics
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.LeBytesBridge

private theorem validRef {q : Query} {p : PtrVal}
    (valid : ValidEntryArgsTb body_3 q) (args : q.args = [.ptr p]) :
    refValidInMemTb (entryMemoryWithCaller q.callerMem) .shared ty_2 (.ptr p)
      { isFreeze := true } none = .ok () := by
  have h := valid.2.2.1
  rw [args] at h
  have refs : tbRefsValidList {} (entryMemoryWithCaller q.callerMem)
      1 [.ref .shared ty_2] [.ptr p] = true := bool_and_left h
  unfold tbRefsValidList at refs
  dsimp only at refs
  cases hr : refsValidInMemTb (entryMemoryWithCaller q.callerMem)
      (.ref .shared ty_2) (.ptr p) (lookupLocalFacts 1 [])
      (lookupPointeeSize 1 []) [] [] with
  | ok u => cases u; exact hr
  | error k => rw [hr] at refs; cases refs

private theorem validAllocation {m : MemoryState} {p : PtrVal}
    (valid : refValidInMemTb m .shared ty_2 (.ptr p)
      { isFreeze := true } none = .ok ()) :
    ∃ id a, p.allocId = some id ∧ findAllocation id m.allocations = some a ∧
      a.live = true ∧ isInBounds a p.offsetBytes.toNat 56 = true ∧
      isAligned a p.offsetBytes.toNat 3 = true ∧
      tbDecodeOwnedValid m false [id] ty_2
        ((a.bytes.drop p.offsetBytes.toNat).take 56) = .ok () := by
  cases p with
  | mk alloc off w =>
    cases alloc with
    | none =>
      -- The 56-byte pointee rules out a provenance-free reference.
      change (if Nat.beq off.toNat 0 || true ||
          !Nat.beq (Nat.mod off.toNat 8) 0 then Except.error FaultKind.undefined
        else tbDecodeOwnedValid m false [] ty_2 []) = .ok () at valid
      rw [Bool.or_true] at valid
      cases valid
    | some id =>
      change (match checkRefAllocTb m id off.toNat 56 (some 3) .shared with
        | .error k => Except.error k
        | .ok a => tbDecodeOwnedValid m false [id] ty_2
            ((a.bytes.drop off.toNat).take 56)) = .ok () at valid
      unfold checkRefAllocTb at valid
      cases hf : findAllocation id m.allocations with
      | none => rw [hf] at valid; cases valid
      | some a =>
        rw [hf] at valid
        dsimp only at valid
        cases bad : (!a.live || !isInBounds a off.toNat 56 ||
              !isAligned a off.toNat 3) with
        | true => rw [ite_bool_true bad] at valid; cases valid
        | false =>
          rw [ite_bool_false bad] at valid
          let ⟨h, ha⟩ := bool_or_eq_false bad
          let ⟨hl, hb⟩ := bool_or_eq_false h
          exact ⟨id, a, rfl, hf, bool_not_false_eq_true hl,
            bool_not_false_eq_true hb, bool_not_false_eq_true ha, valid⟩

private theorem decodedFields {m : MemoryState} {id : AllocId}
    {bs : List AllocByte} {l : StructLayout} {fs : List MirTy}
    {lay : LayoutData}
    (valid : tbDecodeOwnedValid m false [id] (.struct_ l fs) bs = .ok ())
    (layout : layoutOfTyV2 (.struct_ l fs) = some lay)
    (len : bs.length = lay.size) :
    ∃ vs, decodeStructFieldsV2 profileV2TargetEndian bs l.fieldOffsets fs =
      .ok (some vs) := by
  dsimp only [tbDecodeOwnedValid, decodeValV2] at valid
  simp only [layout, len, nat_beq_refl] at valid
  cases h : decodeStructFieldsV2 profileV2TargetEndian bs l.fieldOffsets fs with
  | error k => rw [h] at valid; cases valid
  | ok vs =>
    cases vs with
    | none => rw [h] at valid; cases valid
    | some vs => exact ⟨vs, rfl⟩

private theorem decodedCons {bs : List AllocByte} {off : Nat} {offs : List Nat}
    {ty : MirTy} {tys : List MirTy} {vs : List Val} {layout : LayoutData}
    (valid : decodeStructFieldsV2 profileV2TargetEndian bs (off :: offs)
      (ty :: tys) = .ok (some vs))
    (hl : layoutOfTyV2 ty = some layout) :
    (∃ v, decodeValV2 profileV2TargetEndian ty
      ((bs.drop off).take layout.size) = .ok (some v)) ∧
      ∃ rest, decodeStructFieldsV2 profileV2TargetEndian bs offs tys =
        .ok (some rest) := by
  rw [decodeStructFieldsV2, hl] at valid
  dsimp only at valid
  cases hd : decodeValV2 profileV2TargetEndian ty
      ((bs.drop off).take layout.size) with
  | error k => rw [hd] at valid; cases valid
  | ok v =>
    rw [hd] at valid
    cases ht : decodeStructFieldsV2 profileV2TargetEndian bs offs tys with
    | error k => rw [ht] at valid; cases v <;> cases valid
    | ok tail =>
      rw [ht] at valid
      cases v with
      | none => cases valid
      | some v =>
        cases tail with
        | none => cases valid
        | some tail => exact ⟨⟨v, rfl⟩, tail, rfl⟩

-- The decoder visits fields in declaration order. It uses the captured
-- offsets for the byte ranges, so the count starts 48 bytes into the
-- record even when the record starts partway through an allocation.
private theorem countInitialized {m : MemoryState} {id : AllocId}
    {a : Allocation} {off : Nat} (room : off + 56 ≤ a.bytes.length)
    (valid : tbDecodeOwnedValid m false [id] ty_2
      ((a.bytes.drop off).take 56) = .ok ()) :
    ∃ xs, initBytes? ((a.bytes.drop (off + 48)).take 8) = some xs := by
  let ⟨_, fields⟩ :=
    decodedFields valid rfl (list_drop_take_len off 56 a.bytes room)
  let ⟨_, tail1⟩ := (decodedCons fields rfl).2
  let ⟨_, tail2⟩ := (decodedCons tail1 rfl).2
  let ⟨_, tail3⟩ := (decodedCons tail2 rfl).2
  let ⟨v, decoded⟩ := (decodedCons tail3 rfl).1
  change decodeVal profileV2TargetEndian (.int .isize false)
    ((((a.bytes.drop off).take 56).drop 48).take 8) = .ok (some v) at decoded
  rw [V2Memory.Internal.list_take_drop, V2Memory.Internal.list_drop_drop,
    V2Memory.Internal.list_take_take_le _ _ _ (by decide)] at decoded
  unfold decodeVal at decoded
  dsimp only [layoutOfTy] at decoded
  have len := list_drop_take_len (off + 48) 8 a.bytes room
  rw [len] at decoded
  cases h : initBytes? ((a.bytes.drop (off + 48)).take 8) with
  | none => rw [h] at decoded; cases decoded
  | some xs => exact ⟨xs, rfl⟩

private theorem readNat_eq (xs : List UInt8) :
    readNat xs.length (xs.map UInt8.toBitVec) =
      decodeUInt profileV2TargetEndian xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.toNat + 256 * readNat xs.length (xs.map UInt8.toBitVec) =
      x.toNat + 256 * decodeUInt profileV2TargetEndian xs
    rw [ih]

private theorem countAligned {a : Allocation} {off : Nat}
    (align : isAligned a off 3 = true) : isAligned a (off + 48) 3 = true := by
  change (Nat.ble 3 a.alignLog2 && Nat.beq (Nat.mod (off + 8 * 6) 8) 0) = true
  rw [nat_add_mul_mod_self_left]
  exact align

theorem projectedRead {tys : List MirTy} {locals : List LocalSlot}
    {m : MemoryState} {p : PtrVal}
    {id : AllocId} {a : Allocation} {count : Nat}
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? locals 1 =
      some (.immediate (some (.ptr p))))
    (hid : p.allocId = some id)
    (find : findAllocation id m.allocations = some a)
    (live : a.live = true) (room : isInBounds a p.offsetBytes.toNat 56 = true)
    (align : isAligned a p.offsetBytes.toNat 3 = true)
    (small : p.offsetBytes.toNat + 48 < Nat.pow 2 64)
    (decoded : decodeValV2 profileV2TargetEndian (.int .isize false)
      ((a.bytes.drop (p.offsetBytes.toNat + 48)).take 8) =
        .ok (some (word count))) :
    readPlaceV2 tys locals
      m false ⟨1, [.deref, .field 3 (.int .isize false)]⟩ =
      .ok (.int .isize false, some (word count),
        locals, m) := by
  have bytes : readBytes m ⟨id, p.offsetBytes.toNat + 48⟩ 8 3 =
      .ok ((a.bytes.drop (p.offsetBytes.toNat + 48)).take 8) :=
    readBytes_ok_of_alloc find live room (countAligned align)
  have load : loadPlaceLeafAtV2 m (.rawPtr .shared ty_2)
      [.deref, .field 3 (.int .isize false)] (.int .isize false)
      ⟨id, p.offsetBytes.toNat + 48⟩ = .ok (some (word count)) := by
    change (match readBytes m ⟨id, p.offsetBytes.toNat + 48⟩ 8 3 with
      | .error k => Except.error k
      | .ok bs => decodeValV2 profileV2TargetEndian (.int .isize false) bs) = _
    rw [bytes]
    exact decoded
  unfold readPlaceV2
  dsimp only
  rw [ty, val]
  change readDerefProjectedV2 locals m true ty_2 (.immediate (some (.ptr p)))
    [.field 3 (.int .isize false)] = _
  simp only [readDerefProjectedV2, show isUnsizedTy ty_2 = false from rfl,
    show layoutOfTyV2 ty_2 = some ⟨56, 3⟩ from rfl,
    show projectMemoryLayoutV2 ty_2 [.field 3 (.int .isize false)] =
      .ok (.int .isize false, 48) from rfl,
    show layoutOfTyV2 (.int .isize false) = some ⟨8, 3⟩ from rfl,
    hid, find, align, live, room, blt_true_of_lt small, load]
  rfl

/-- The copy of field 3 reads the cached count without changing memory or
locals. Entry validity supplies initialization and bounds. Tree Borrows
also checks provenance, which integer decoding discards. -/
theorem readCount (q : Query) (p : PtrVal)
    (valid : ValidEntryArgsTb body_3 q) (args : q.args = [.ptr p])
    (clean : Count.Clean q.callerMem p) :
    ∃ id a count, p.allocId = some id ∧
      findAllocation id q.callerMem.allocations = some a ∧
      a.live = true ∧ p.offsetBytes.toNat + 56 ≤ a.bytes.length ∧
      Count.Cached q.callerMem p count ∧ count < 18446744073709551616 ∧
      tbCheckMemProvOk (entryMemoryWithCaller q.callerMem) id
        (p.offsetBytes.toNat + 48) 8 (.int .isize false) (word count) = true ∧
      readPlaceV2 body_3.locals (initLocalsLoop body_3 q.args 0 body_3.locals)
        (entryMemoryWithCaller q.callerMem) false
        ⟨1, [.deref, .field 3 (.int .isize false)]⟩ =
          .ok (.int .isize false, some (word count),
            initLocalsLoop body_3 q.args 0 body_3.locals,
            entryMemoryWithCaller q.callerMem) := by
  let ⟨id, a, hid, find, live, room, align, decoded⟩ :=
    validAllocation (validRef valid args)
  have bounds : p.offsetBytes.toNat + 56 ≤ a.bytes.length :=
    Nat.le_of_ble_eq_true room
  let ⟨xs, init⟩ := countInitialized bounds decoded
  have len := list_drop_take_len (p.offsetBytes.toNat + 48) 8 a.bytes bounds
  have size := (initBytes?_length init).trans len
  let count := decodeUInt profileV2TargetEndian xs
  refine ⟨id, a, count, hid, find, live, bounds,
    ⟨id, a, xs, hid, find, init, size, ?_⟩, ?_, ?_, ?_⟩
  · have eq := readNat_eq xs
    rw [size] at eq
    exact eq.symm
  · have lt := decodeUInt_lt profileV2TargetEndian xs
    rw [size] at lt
    exact lt
  · unfold tbCheckMemProvOk
    rw [find]
    exact clean id a hid find
  · have limit := entryMemoryWithCaller_bytes_lt q.callerMem valid.1 find
    have small : p.offsetBytes.toNat + 48 < Nat.pow 2 64 :=
      Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_left (by decide) _) bounds) limit
    rw [args]
    exact projectedRead rfl rfl hid find live room align small
      (decodeVal_int_of_initBytes? profileV2TargetEndian .isize false
        len init).1

end CountLoad
