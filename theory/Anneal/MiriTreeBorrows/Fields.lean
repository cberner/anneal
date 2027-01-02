-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MiriTreeBorrows.Entry
public import Anneal.MiriTreeBorrows.Memory
public import Anneal.MiriTreeBorrows.Steps
public import Anneal.MirWp.V2Memory.RefValidCore
public import Trusted.MirSemantics.Boundary

public section

/-!
Structs behind a reference argument: what they hold, and the steps that load or
borrow a field.
-/

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MiriTreeBorrows

namespace Anneal.MiriTreeBorrows.Stored

variable {m : MemoryState} {aid : AllocId} {a : Allocation} {off : Nat}
  {lay : LayoutData}

/-- The first field of a struct, and the others. -/
private theorem decode_cons {endian : TargetEndian} {bytes : List AllocByte}
    {off : Nat} {offs : List Nat} {ty : MirTy} {tys : List MirTy}
    {vs : List Val}
    (h : decodeStructFieldsV2 endian bytes (off :: offs) (ty :: tys) =
      .ok (some vs)) :
    ∃ lay v rest, layoutOfTyV2 ty = some lay ∧
      decodeValV2 endian ty ((bytes.drop off).take lay.size) = .ok (some v) ∧
      decodeStructFieldsV2 endian bytes offs tys = .ok (some rest) ∧
      vs = v :: rest := by
  -- As in `Steps.reborrow_ref`, state the case instead of using `unfold`.
  have h : (match layoutOfTyV2 ty with
    | none => (.error .unsupported : Except FaultKind (Option (List Val)))
    | some lay =>
      match decodeValV2 endian ty ((bytes.drop off).take lay.size),
          decodeStructFieldsV2 endian bytes offs tys with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok none, _ => .ok none
      | _, .ok none => .ok none
      | .ok (some v), .ok (some vs) => .ok (some (v :: vs))) =
    .ok (some vs) := h
  cases hl : layoutOfTyV2 ty with
  | none => rw [hl] at h; cases h
  | some lay =>
    rw [hl] at h
    dsimp only at h
    cases hv : decodeValV2 endian ty ((bytes.drop off).take lay.size) with
    | error k => rw [hv] at h; cases h
    | ok o =>
      rw [hv] at h
      cases hr : decodeStructFieldsV2 endian bytes offs tys with
      | error k => rw [hr] at h; cases o <;> cases h
      | ok os =>
        rw [hr] at h
        cases o with
        | none => cases h
        | some v =>
          cases os with
          | none => cases h
          | some rest => cases h; exact ⟨lay, v, rest, rfl, hv, rfl, rfl⟩

private theorem decode_field {endian : TargetEndian} {bytes : List AllocByte} :
    ∀ {offs : List Nat} {fs : List MirTy} {vs : List Val} {i sub : Nat}
      {fty : MirTy} {flay : LayoutData},
      decodeStructFieldsV2 endian bytes offs fs = .ok (some vs) →
      Trusted.MirSemantics.getElem? offs i = some sub →
      Trusted.MirSemantics.getElem? fs i = some fty →
      layoutOfTyV2 fty = some flay →
      ∃ v, Trusted.MirSemantics.getElem? vs i = some v ∧
        decodeValV2 endian fty ((bytes.drop sub).take flay.size) = .ok (some v)
  | [], _, _, _, _, _, _, _, h, _, _ => nomatch h
  | _ :: _, [], _, _, _, _, _, _, _, h, _ => nomatch h
  | off :: offs, ty :: tys, vs, i, sub, fty, flay, h, hoff, hty, hlay => by
    let ⟨lay, v, rest, hl, hv, hr, he⟩ := decode_cons h
    subst he
    cases i with
    | zero =>
      cases hoff
      cases hty
      rw [hl] at hlay
      cases hlay
      exact ⟨v, rfl, hv⟩
    | succ i => exact decode_field (i := i) (vs := rest) hr hoff hty hlay

private theorem decode_length {endian : TargetEndian}
    {bytes : List AllocByte} :
    ∀ {offs : List Nat} {fs : List MirTy} {vs : List Val},
      decodeStructFieldsV2 endian bytes offs fs = .ok (some vs) →
      vs.length = fs.length
  | [], [], vs, h => by cases h; rfl
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | off :: offs, ty :: tys, vs, h => by
    let ⟨_, _, _, _, _, hr, he⟩ := decode_cons h
    subst he
    exact congrArg (· + 1) (decode_length hr)

private theorem decode_struct {endian : TargetEndian} {bytes : List AllocByte}
    {l : StructLayout} {fs : List MirTy} {lay : LayoutData} {v : Val}
    (hlay : layoutOfTyV2 (.struct_ l fs) = some lay)
    (h : decodeValV2 endian (.struct_ l fs) bytes = .ok (some v)) :
    ∃ vs, v = .tuple vs ∧
      decodeStructFieldsV2 endian bytes l.fieldOffsets fs = .ok (some vs) := by
  have h : (match layoutOfTyV2 (.struct_ l fs) with
    | none => (.error .unsupported : Except FaultKind (Option Val))
    | some lay =>
      if !Nat.beq bytes.length lay.size then .error .unsupported
      else
        match decodeStructFieldsV2 endian bytes l.fieldOffsets fs with
        | .error k => .error k
        | .ok none => .ok none
        | .ok (some vs) => .ok (some (.tuple vs))) = .ok (some v) := h
  rw [hlay] at h
  dsimp only at h
  have ⟨_, h⟩ := V2Memory.Internal.ite_err_eq_ok h
  cases hs : decodeStructFieldsV2 endian bytes l.fieldOffsets fs with
  | error k => rw [hs] at h; cases h
  | ok o =>
    rw [hs] at h
    cases o with
    | none => cases h
    | some vs => cases h; exact ⟨vs, rfl, rfl⟩

private theorem decode_fields {l : StructLayout} {fs : List MirTy}
    {vs : List Val} (h : Held m aid a off lay (.struct_ l fs) (.tuple vs)) :
    decodeStructFieldsV2 profileV2TargetEndian
      ((a.bytes.drop off).take lay.size) l.fieldOffsets fs = .ok (some vs) := by
  let ⟨_, he, hs⟩ := decode_struct h.layout h.decodes
  cases he
  exact hs

end Anneal.MiriTreeBorrows.Stored

namespace Anneal.MiriTreeBorrows.Held

variable {m : MemoryState} {aid : AllocId} {a : Allocation} {off : Nat}
  {lay : LayoutData}

/-- A struct holds its fields. -/
theorem field {l : StructLayout}
    {fs : List MirTy} {vs : List Val} {i sub : Nat}
    {fty : MirTy} {flay : LayoutData}
    (h : Held m aid a off lay (.struct_ l fs) (.tuple vs))
    (hoff : Trusted.MirSemantics.getElem? l.fieldOffsets i = some sub)
    (hty : Trusted.MirSemantics.getElem? fs i = some fty)
    (hlay : layoutOfTyV2 fty = some flay)
    (hin : sub + flay.size ≤ lay.size) (halign : flay.alignLog2 = lay.alignLog2)
    (hmod : Nat.mod sub (Nat.pow 2 lay.alignLog2) = 0) :
    ∃ v, Trusted.MirSemantics.getElem? vs i = some v ∧
      Held m aid a (off + sub) flay fty v := by
  let ⟨v, hv, hdec⟩ :=
    Stored.decode_field (Stored.decode_fields h) hoff hty hlay
  refine ⟨v, hv, hlay, h.find, h.live, ?_, ?_, ?_⟩
  · refine Nat.ble_eq_true_of_le
      (Nat.le_trans ?_ (Nat.le_of_ble_eq_true h.bounds))
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hin off
  · have ha := h.aligned
    unfold isAligned at ha
    unfold isAligned
    rw [halign, bool_and_left ha]
    have h0 : Nat.mod off (Nat.pow 2 lay.alignLog2) = 0 :=
      nat_eq_of_beq (bool_and_right ha)
    have hdiv : Nat.pow 2 lay.alignLog2 *
        Nat.div off (Nat.pow 2 lay.alignLog2) +
          Nat.mod off (Nat.pow 2 lay.alignLog2) = off := Nat.div_add_mod off _
    rw [h0, Nat.add_zero] at hdiv
    have h1 : Nat.mod (off + sub) (Nat.pow 2 lay.alignLog2) = 0 := by
      rw [← hdiv, Nat.add_comm]
      exact (Nat.add_mul_mod_self_left sub _ _).trans hmod
    change Nat.beq (Nat.mod (off + sub) (Nat.pow 2 lay.alignLog2)) 0 = true
    rw [h1]
    rfl
  · rw [V2Memory.Internal.list_take_drop, V2Memory.Internal.list_drop_drop,
      V2Memory.Internal.list_take_take_le _ _ _
      (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hin))] at hdec
    exact hdec

theorem fields_length {l : StructLayout} {fs : List MirTy} {vs : List Val}
    (h : Held m aid a off lay (.struct_ l fs) (.tuple vs)) :
    vs.length = fs.length :=
  Stored.decode_length (Stored.decode_fields h)

end Anneal.MiriTreeBorrows.Held

namespace Anneal.MiriTreeBorrows.Stored

variable {m : MemoryState} {aid : AllocId} {a : Allocation} {off : Nat}
  {lay : LayoutData}

theorem field {l : StructLayout} {fs : List MirTy} {vs : List Val} {i sub : Nat}
    {fty : MirTy} {flay : LayoutData}
    (h : Stored m aid a off lay (.struct_ l fs) (.tuple vs))
    (hoff : Trusted.MirSemantics.getElem? l.fieldOffsets i = some sub)
    (hty : Trusted.MirSemantics.getElem? fs i = some fty)
    (hlay : layoutOfTyV2 fty = some flay)
    (hin : sub + flay.size ≤ lay.size) (halign : flay.alignLog2 = lay.alignLog2)
    (hmod : Nat.mod sub (Nat.pow 2 lay.alignLog2) = 0) :
    ∃ v, Trusted.MirSemantics.getElem? vs i = some v ∧
      Stored m aid a (off + sub) flay fty v :=
  let ⟨v, hv, hheld⟩ := h.toHeld.field hoff hty hlay hin halign hmod
  ⟨v, hv, hheld, h.writable⟩

end Anneal.MiriTreeBorrows.Stored

namespace Anneal.MiriTreeBorrows.Fields

/-- What a reference to a struct that a caller passes points to. -/
theorem held_of_ref {m : MemoryState} {req : Mutability} {l : StructLayout}
    {fs : List MirTy} {lay : LayoutData} {p : PtrVal}
    (hlay : layoutOfTyV2 (.struct_ l fs) = some lay)
    (hsize : 0 < lay.size)
    (hcell : tyContainsUnsafeCellOrAtomic (.struct_ l fs) = false)
    (hdata : isOwnedDataTyV2 (.struct_ l fs) = true)
    (hview : isByteViewV2 (.struct_ l fs) = false)
    (h : refValidInMem m req (.struct_ l fs) (.ptr p) = .ok ()) :
    ∃ aid a vs, p.allocId = some aid ∧
      Held m aid a p.offsetBytes.toNat lay (.struct_ l fs) (.tuple vs) ∧
      (req = .mut → a.mutability = .mut) ∧
      recOwnedValidFromV2 m (Mutability.beq req .mut) [aid] (.struct_ l fs)
        (.tuple vs) = .ok () := by
  have hflat : unsupportedSizedRefV2 (.struct_ l fs) = false := by
    unfold unsupportedSizedRefV2
    rw [hdata, Bool.or_true, Bool.not_true, Bool.and_false]
  rw [V2Memory.Internal.refValidInMem_ptr_eq m req (.struct_ l fs) p rfl] at h
  unfold V2Memory.Internal.refPtrBody at h
  rw [show isKeyEnumReceiverV2 (.struct_ l fs) = false from rfl,
    ite_false_of (fun h => nomatch h), hflat,
    ite_false_of (fun h => nomatch h), hlay] at h
  dsimp only at h
  have hblt : Nat.blt 0 lay.size = true := Nat.ble_eq_true_of_le hsize
  cases hp : p.allocId with
  | none =>
    rw [hp] at h
    dsimp only at h
    have ⟨h0, _⟩ := V2Memory.Internal.ite_err_eq_ok h
    rw [hblt, Bool.or_true] at h0
    cases h0
  | some aid =>
    rw [hp] at h
    dsimp only at h
    cases hf : findAllocation aid m.allocations with
    | none => rw [hf] at h; cases h
    | some a =>
      rw [hf] at h
      dsimp only at h
      have ⟨h1, h⟩ := V2Memory.Internal.ite_err_eq_ok h
      have ⟨h2, h⟩ := V2Memory.Internal.ite_err_eq_ok h
      have ⟨h1, halign⟩ := bool_or_eq_false h1
      have ⟨hlive, hbounds⟩ := bool_or_eq_false h1
      rw [hblt] at h2
      rw [hcell, ite_false_of (fun h => nomatch h)] at h
      cases hd : decodeValV2 profileV2TargetEndian (.struct_ l fs)
          ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
      | error k => rw [hd] at h; cases h
      | ok o =>
        rw [hd] at h
        cases o with
        | none => cases h
        | some v =>
          dsimp only at h
          rw [hview, ite_false_of (fun h => nomatch h)] at h
          have h : recOwnedValidFromV2 m (Mutability.beq req .mut) [aid]
              (.struct_ l fs) v = .ok () := by
            cases hk : keyBufferLoansV2 m (.struct_ l fs) v with
            | error k => rw [hk] at h; cases h
            | ok => rw [hk] at h; exact h
          let ⟨vs, hv, _⟩ := Stored.decode_struct hlay hd
          subst hv
          refine ⟨aid, a, vs, rfl, ⟨hlay, hf, bool_not_false_eq_true hlive,
            bool_not_false_eq_true hbounds, bool_not_false_eq_true halign, hd⟩,
            fun hr => ?_, h⟩
          subst hr
          exact Mutability.beq_iff.mp (bool_not_false_eq_true h2)

/-- What a mutable one points to. -/
theorem of_ref {m : MemoryState} {l : StructLayout} {fs : List MirTy}
    {lay : LayoutData} {p : PtrVal}
    (hlay : layoutOfTyV2 (.struct_ l fs) = some lay)
    (hsize : 0 < lay.size)
    (hcell : tyContainsUnsafeCellOrAtomic (.struct_ l fs) = false)
    (hdata : isOwnedDataTyV2 (.struct_ l fs) = true)
    (hview : isByteViewV2 (.struct_ l fs) = false)
    (h : refValidInMem m .mut (.struct_ l fs) (.ptr p) = .ok ()) :
    ∃ aid a vs, p.allocId = some aid ∧
      Stored m aid a p.offsetBytes.toNat lay (.struct_ l fs) (.tuple vs) ∧
      recOwnedValidFromV2 m true [aid] (.struct_ l fs) (.tuple vs) = .ok () :=
  let ⟨aid, a, vs, hp, hheld, hmut, howned⟩ :=
    held_of_ref hlay hsize hcell hdata hview h
  ⟨aid, a, vs, hp, ⟨hheld, hmut rfl⟩, howned⟩

/-! ## Byte vectors -/

/-- The buffer that a struct owns through its first field. -/
theorem owned_buffer {m : MemoryState} {aid : AllocId} {l : StructLayout}
    {fs : List MirTy} {vs : List Val} {elem : MirTy} {buf : PtrVal}
    {cap len : UInt64} (hclosed : recResolveV2 none elem = some elem)
    (hheap : tyHasHeapHandleV2 elem = false)
    (h : recOwnedValidFromV2 m true [aid] (.struct_ l (.vec elem :: fs))
      (.tuple (.vec buf cap len :: vs)) = .ok ()) :
    (∀ b, buf.allocId = some b → Nat.beq aid b = false) ∧
      Nat.blt cap.toNat isizeMaxBytes = true ∧
      ownedHeapBufValidInMem m true elem buf cap len = .ok () := by
  unfold recOwnedValidFromV2 recOwnedValidAtV2 at h
  dsimp only [recOwnedWalkV2, recOwnedWalkListV2] at h
  rw [hclosed] at h
  dsimp only at h
  cases hstr : stringFieldsValidV2 m l (.vec elem :: fs)
      (.vec buf cap len :: vs) with
  | false => rw [hstr] at h; cases h
  | true =>
  rw [hstr] at h
  dsimp only [Bool.not] at h
  rw [ite_false_of (fun h => nomatch h)] at h
  cases hcap : Nat.blt cap.toNat isizeMaxBytes with
  | false => rw [hcap] at h; cases h
  | true =>
    rw [hcap] at h
    dsimp only [Bool.not, recEnterBufV2] at h
    rw [ite_false_of (fun h => nomatch h), hheap] at h
    cases hp : buf.allocId with
    | none =>
      rw [hp] at h
      dsimp only at h
      cases ho : ownedHeapBufValidInMem m true elem buf cap len with
      | error k => rw [ho] at h; cases h
      | ok => exact ⟨(fun _ h => nomatch h), rfl, rfl⟩
    | some b =>
      rw [hp] at h
      dsimp only at h
      cases hb : allocIdListContains b [aid] with
      | true => rw [hb] at h; cases h
      | false =>
        rw [hb, ite_false_of (fun h => nomatch h)] at h
        dsimp only at h
        cases ho : ownedHeapBufValidInMem m true elem buf cap len with
        | error k => rw [ho] at h; cases h
        | ok =>
          exact ⟨(fun _ h => (Option.some.inj h) ▸ (bool_or_eq_false hb).1),
            rfl, rfl⟩

/-- The contents of a byte vector are a valid slice, if it has a buffer or
not. -/
theorem slice_of_buffer {m : MemoryState} {buf : PtrVal} {cap len : UInt64}
    (h : ownedHeapBufValidInMem m true (.int .i8 false) buf cap len = .ok ()) :
    buf.width = .isize ∧ sliceFromRawPartsCheck m true 1 0 buf len =
      .ok (.slicePtr buf len) := by
  have h : heapBufValidInMem m true (.int .i8 false) buf cap len = .ok () := by
    unfold ownedHeapBufValidInMem at h
    cases hb : heapBufValidInMem m true (.int .i8 false) buf cap len with
    | error k => rw [hb] at h; cases h
    | ok => rfl
  unfold heapBufValidInMem at h
  have ⟨hw, h⟩ := V2Memory.Internal.ite_err_eq_ok h
  rw [show layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ from rfl] at h
  dsimp only at h
  have ⟨hle, h⟩ := V2Memory.Internal.ite_err_eq_ok h
  have ⟨hcap, h⟩ := V2Memory.Internal.ite_err_eq_ok h
  have hle : len.toNat ≤ cap.toNat :=
    Nat.le_of_ble_eq_true (bool_not_false_eq_true hle)
  have hlt : Nat.blt (len.toNat * 1) isizeMaxBytes = true := by
    have hc := lt_of_blt_true (bool_not_false_eq_true hcap)
    exact blt_true_of_lt
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 1 hle) hc)
  refine ⟨IntWidth.beq_iff.mp (bool_not_false_eq_true hw), ?_⟩
  rw [ite_false_of (fun h => nomatch h)] at h
  unfold sliceFromRawPartsCheck
  dsimp only
  cases hc : Nat.beq cap.toNat 0 with
  | true =>
    rw [hc, ite_true_of rfl] at h
    have h0 : len.toNat = 0 :=
      Nat.le_zero.mp (nat_eq_of_beq hc ▸ hle)
    let ⟨o, ho⟩ := sliceRefRawCheck_of_zeroCap (isMut := true)
      (elemSize := 1) (len := len) (by rw [h0]) h
    rw [ho, h0]
    cases o <;> rfl
  | false =>
    rw [hc, ite_false_of (fun h => nomatch h)] at h
    cases hp : buf.allocId with
    | none => rw [hp] at h; cases h
    | some b =>
      rw [hp] at h
      dsimp only at h
      cases hf : findAllocation b m.allocations with
      | none => rw [hf] at h; cases h
      | some a =>
        rw [hf] at h
        dsimp only at h
        have ⟨h1, h⟩ := V2Memory.Internal.ite_err_eq_ok h
        have ⟨h2, h⟩ := V2Memory.Internal.ite_err_eq_ok h
        rw [ite_true_of (show isIntMirTy (.int .i8 false) = true from rfl)] at h
        have ⟨h3, _⟩ := V2Memory.Internal.ite_err_eq_ok h
        have ⟨h1, halign⟩ := bool_or_eq_false h1
        have ⟨hlive, hbounds⟩ := bool_or_eq_false h1
        have hin : isInBounds a buf.offsetBytes.toNat (len.toNat * 1) = true :=
          Nat.ble_eq_true_of_le (Nat.le_trans
            (Nat.add_le_add_left (Nat.mul_le_mul_right 1 hle) _)
            (Nat.le_of_ble_eq_true (bool_not_false_eq_true hbounds)))
        have hraw : sliceRefRawCheck m true 1 0 buf len = .ok (some a) := by
          unfold sliceRefRawCheck
          dsimp only
          rw [hlt, hp]
          dsimp only
          rw [hf]
          dsimp only
          rw [hlive, hin, halign]
          have h2 : (!Mutability.beq a.mutability .mut) = false := h2
          rw [h2, Bool.and_false]
          rfl
        rw [hraw]
        dsimp only
        rw [h3]
        rfl

/-! ## Steps that use a field -/

section

variable {tmeta : TbTypeMeta} {tys : List MirTy} {ls : List LocalSlot}
  {ts : List TbTagVal} {st st' : StateTb} {vtables : List VTableDesc}
  {src i sub : Nat} {from_ : Mutability} {l : StructLayout} {fs : List MirTy}
  {vs : List Val} {fty : MirTy} {aid : AllocId} {off : UInt64} {a : Allocation}
  {lay flay : LayoutData} {v : Val} {tag : Option Nat} {tv : TbTagVal}

/-- `copy (*src).i` if `src` is a reference to a struct. -/
theorem load_field {tb : MiriTbState}
    (hty : Trusted.MirSemantics.getElem? tys src =
      some (.ref from_ (.struct_ l fs)))
    (hslot : Trusted.MirSemantics.getElem? ls src =
      some (.immediate (some (.ptr ⟨some aid, off, .isize⟩))))
    (htag : (Trusted.MirSemantics.getElem? ts src).getD .none = .ptrTag tag)
    (hproj : projectMemoryLayoutV2 (.struct_ l fs) [.field i fty] =
      .ok (fty, sub))
    (halign : underAlignedPlaceAlignV2 (.rawPtr .shared (.struct_ l fs))
      [.deref, .field i fty] = none)
    (hbase : Held st.mem aid a off.toNat lay (.struct_ l fs) (.tuple vs))
    (hv : Held st.mem aid a (off.toNat + sub) flay fty v)
    (hlt : off.toNat + sub < Nat.pow 2 64)
    (hplain : tbValBytesProvOk
      ((a.bytes.drop (off.toNat + sub)).take flay.size) v fty = true)
    (hacc : tbAccessMem st (some aid) tag (off.toNat + sub) flay.size .read =
      .ok { st with tbState := tb })
    (htv : tbReadValTags aid (off.toNat + sub) fty v st.memTags = tv) :
    evalOperandToSlotTb tys ls ts st (.copy ⟨src, [.deref, .field i fty]⟩) =
      .ok (fty, some v, tv, ls, ts, { st with tbState := tb }) := by
  have hread : readPlaceV2 tys ls st.mem false ⟨src, [.deref, .field i fty]⟩ =
      .ok (fty, some v, ls, st.mem) := by
    unfold readPlaceV2
    rw [hty, hslot]
    dsimp only [List.isEmpty, Bool.not, resolveIndexProjsV2, consResolvedProjV2]
    rw [ite_false_of (fun h => nomatch h), ite_true_of rfl]
    unfold readDerefProjectedV2
    rw [show isUnsizedTy (.struct_ l fs) = false from rfl,
      ite_false_of (fun h => nomatch h), hbase.layout]
    dsimp only
    rw [hproj]
    dsimp only
    rw [hv.layout]
    dsimp only
    rw [hbase.find]
    dsimp only
    rw [hbase.aligned, hbase.live, hbase.bounds,
      show Nat.blt (off.toNat + sub) (Nat.pow 2 64) = true from
        blt_true_of_lt hlt]
    dsimp only [Bool.not, Bool.or, Bool.and]
    rw [ite_false_of (fun h => nomatch h)]
    unfold loadPlaceLeafAtV2
    rw [halign]
    dsimp only
    rw [hv.load]
  dsimp only [evalOperandToSlotTb]
  unfold readPlaceTb
  rw [hty, hslot, htag]
  dsimp only [readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2,
    consResolvedProjV2, tbExtractPtrTag?, tbCheckDowncastProjs]
  rw [show projsHaveDowncastV2 [.deref, .field i fty] = false from rfl]
  dsimp only [Bool.not]
  rw [ite_false_of (fun h => nomatch h), ite_true_of rfl]
  dsimp only
  rw [hread]
  dsimp only [List.isEmpty]
  rw [ite_false_of (fun h => nomatch h), hproj]
  dsimp only
  unfold tbCommitMemRead
  rw [hv.layout]
  dsimp only
  rw [hacc]
  dsimp only
  have hprov : tbCheckMemProvOk st.mem aid (off.toNat + sub) flay.size fty v =
      true := by
    unfold tbCheckMemProvOk
    rw [hv.find]
    exact hplain
  rw [hprov, htv]
  rfl

/-- `&(*src).i` if `src` is a reference to a struct. -/
theorem ref_field {d : LocalId} {req : Mutability} {tag' : TbTagVal}
    {foff : UInt64}
    (hty : Trusted.MirSemantics.getElem? tys src =
      some (.ref from_ (.struct_ l fs)))
    (hslot : Trusted.MirSemantics.getElem? ls src =
      some (.immediate (some (.ptr ⟨some aid, off, .isize⟩))))
    (htag : (Trusted.MirSemantics.getElem? ts src).getD .none = .ptrTag tag)
    (hmut : (Mutability.beq from_ .shared && Mutability.beq req .mut) = false)
    (hproj : projectMemoryLayoutV2 (.struct_ l fs) [.field i fty] =
      .ok (fty, sub))
    (halign : pathIsUnderAlignedV2 (.ref from_ (.struct_ l fs))
      [.deref, .field i fty] = false)
    (hdown : projsDowncastMutUnsafeV2 (.ref from_ (.struct_ l fs))
      [.deref, .field i fty] = false)
    (hbase : Stored st.mem aid a off.toNat lay (.struct_ l fs) (.tuple vs))
    (hoff : UInt64.ofNat (off.toNat + sub) = foff)
    (hvalid : refValidInMemTb st.mem req fty
      (.ptr ⟨some aid, foff, .isize⟩)
      (lookupLocalFacts d tmeta.localFacts)
      (lookupPointeeSize d tmeta.pointeeSizes) vtables = .ok ())
    (hre : tbReborrowVal st none .default_ false (.ref req fty)
      (.ptr ⟨some aid, foff, .isize⟩) (.ptrTag tag)
      (lookupLocalFacts d tmeta.localFacts)
      (lookupPointeeSize d tmeta.pointeeSizes) vtables = .ok (st', tag')) :
    evalRvalueTb tmeta (some d) tys ls ts st (.ref req fty)
        (.ref req ⟨src, [.deref, .field i fty]⟩) vtables =
      .ok (.ptr ⟨some aid, foff, .isize⟩, tag', ls, ts, st') := by
  have h1 : ¬ (pathIsUnderAlignedV2 (.ref from_ (.struct_ l fs))
      [.deref, .field i fty] = true) := by
    rw [halign]
    exact fun h => nomatch h
  have h2 : ¬ ((Mutability.beq req .mut &&
      (projsDowncastMutUnsafeV2 (.ref from_ (.struct_ l fs))
          [.deref, .field i fty] ||
        mutBorrowOnlySequentialV2 (.ref from_ (.struct_ l fs))
          [.deref, .field i fty])) = true) := by
    rw [hdown, show mutBorrowOnlySequentialV2 (.ref from_ (.struct_ l fs))
      [.deref, .field i fty] = false from rfl, Bool.or_false, Bool.and_false]
    exact fun h => nomatch h
  dsimp only [evalRvalueTb, evalRefRvalueTb, tbTouchIndexProjs,
    resolveIndexProjsV2, consResolvedProjV2]
  rw [hty]
  dsimp only [Option.getD]
  rw [ite_false_of h1, ite_false_of h2]
  dsimp only [placeAddrTb]
  rw [hty, hslot, htag]
  dsimp only [readSlotValTb, tbExtractPtrTag?]
  rw [show isUnsizedTy (.struct_ l fs) = false from rfl,
    ite_false_of (fun h => nomatch h), hbase.layout]
  dsimp only
  rw [hproj]
  dsimp only
  rw [hbase.find]
  dsimp only
  have h3 : ¬ ((!a.live || !isInBounds a off.toNat lay.size ||
      !isAligned a off.toNat lay.alignLog2) = true) := by
    rw [hbase.live, hbase.bounds, hbase.aligned]
    exact fun h => nomatch h
  have h4 : ¬ ((true && Mutability.beq from_ .shared &&
      Mutability.beq req .mut) = true) := by
    rw [Bool.true_and, hmut]
    exact fun h => nomatch h
  have h5 : ¬ ((!MirTy.beq (.ref req fty) (.ref req fty)) = true) := by
    rw [mirTy_beq_refl]
    exact fun h => nomatch h
  rw [ite_false_of h3]
  dsimp only
  rw [ite_false_of h4, ite_false_of h5, hoff, hvalid]
  dsimp only
  rw [hre]

end

end Anneal.MiriTreeBorrows.Fields

end
