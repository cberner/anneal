-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Bytes
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Values

public section

/-!
# Locals in memory (`Anneal.AutoV2.Cell`)

A local whose address is taken lives in a stack allocation. The checker admits
that for integers, integer arrays, `Range<usize>`, and structs whose fields are
integers or slices, which covers the iterator states of `core`. For these types
a stored value loads unchanged (`cell_codec`).
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A field type of a struct that may live in memory. -/
@[expose] def isCellField : MirTy → Bool
  | .int _ _ => true
  | .ref _ (.slice (.int _ _)) => true
  | _ => false

/-- The window of `n` bytes at `o` is apart from each field. -/
@[expose] noncomputable def isApart (o n : Nat) :
    List Nat → List MirTy → Bool
  | [], [] => true
  | off :: offs, ty :: tys =>
    match layoutOfTyV2 ty with
    | some fl =>
      (Nat.ble (o + n) off || Nat.ble (off + fl.size) o) &&
        isApart o n offs tys
    | none => false
  | [], _ :: _ | _ :: _, [] => false

/-- Fields that may live in memory, each inside `sz` bytes and apart from the
fields after it. -/
@[expose] noncomputable def cellFields (sz : Nat) :
    List Nat → List MirTy → Bool
  | [], [] => true
  | off :: offs, ty :: tys =>
    match layoutOfTyV2 ty with
    | some fl =>
      isCellField ty && Nat.ble (off + fl.size) sz &&
        isApart off fl.size offs tys && cellFields sz offs tys
    | none => false
  | _, _ => false

/-- A type whose locals may live in memory. -/
@[expose] noncomputable def isCellTy : MirTy → Bool
  | .int _ _ => true
  | .array (.int _ _) _ => true
  | .range (.int .isize false) => true
  | .struct_ l fs =>
    match layoutOfTyV2 (.struct_ l fs) with
    | some lay => Nat.beq lay.size l.size && cellFields l.size l.fieldOffsets fs
    | none => false
  | _ => false

/-- `v` survives a store and a load at type `ty`. -/
@[expose] def Codec (ty : MirTy) (v : Val) : Prop :=
  ∃ lay bs, layoutOfTyV2 ty = some lay ∧
    encodeValV2 profileV2TargetEndian ty v = .ok bs ∧
    bs.length = lay.size ∧
    decodeValV2 profileV2TargetEndian ty bs = .ok (some v)

theorem codec_int {w : IntWidth} {s : Bool} {v : Val}
    (h : checkValV2 v (.int w s) = true) : Codec (.int w s) v := by
  exact match int_check_inv h with
  | ⟨b, hv, hb⟩ => by
    subst hv
    exact match int_roundtrip (s := s) hb with
    | ⟨bs, h1, h2, h3⟩ => by exact ⟨intLayout w, bs, rfl, h1, h2, h3⟩

theorem slice_val_inv {v : Val} {mu : Mutability} {e : MirTy}
    (h : checkValV2 v (.ref mu (.slice e)) = true) :
    ∃ o a len, v = .slicePtr ⟨a, o, .isize⟩ len := by
  cases v with
  | slicePtr p len =>
    cases p with
    | mk a o w =>
      have hw : IntWidth.beq w .isize = true := h
      cases w <;> first | exact ⟨o, a, len, rfl⟩ | injection hw
  | ptr p =>
    have h' : (!(MirTy.beq (.slice e) .fmtFormatter &&
      Mutability.beq mu .shared) && !isUnsizedTy (.slice e) &&
      IntWidth.beq p.width .isize) = true := h
    have := bool_and_right (bool_and_left h')
    injection this
  | boxPtr p l => cases l <;> injection h
  | optionVal o => cases o <;> injection h
  | _ => injection h

theorem take_append_length {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).take xs.length = xs
  | [], ys => by cases ys <;> rfl
  | x :: xs, ys => congrArg (x :: ·) (take_append_length xs ys)

theorem drop_append_length {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).drop xs.length = ys
  | [], _ => rfl
  | _ :: xs, ys => drop_append_length xs ys

theorem codec_slice {mu : Mutability} {w : IntWidth} {s : Bool} {v : Val}
    (h : checkValV2 v (.ref mu (.slice (.int w s))) = true) :
    Codec (.ref mu (.slice (.int w s))) v := by
  exact match slice_val_inv h with
  | ⟨o, a, len, hv⟩ => by
    subst hv
    refine ⟨⟨16, 3⟩, (encodeUInt .little 8 o.toNat).map
        (fun b => AllocByte.init b a) ++ (encodeUInt .little 8 len.toNat).map
        (fun b => AllocByte.init b none), rfl, rfl, rfl, ?_⟩
    have h1 : decodeValV2 profileV2TargetEndian (.ref mu (.slice (.int w s)))
        ((encodeUInt .little 8 o.toNat).map (fun b => AllocByte.init b a) ++
          (encodeUInt .little 8 len.toNat).map
            (fun b => AllocByte.init b none)) =
        (match initBytes? ((encodeUInt .little 8 o.toNat).map
              (fun b => AllocByte.init b a)),
            readPtrProv? ((encodeUInt .little 8 o.toNat).map
              (fun b => AllocByte.init b a)),
            initBytes? ((encodeUInt .little 8 len.toNat).map
              (fun b => AllocByte.init b none)) with
          | some pRaw, some prov, some lRaw =>
            .ok (some (.slicePtr
              ⟨prov, UInt64.ofNat (decodeUInt .little pRaw), .isize⟩
              (UInt64.ofNat (decodeUInt .little lRaw))))
          | _, _, _ => .ok none) := by
      cases mu <;> rfl
    rw [h1, initBytes_map, initBytes_map, readPtrProv_map]
    dsimp only
    rw [decode_le8, decode_le8]

theorem codec_range {v : Val}
    (h : checkValV2 v (.range (.int .isize false)) = true) :
    Codec (.range (.int .isize false)) v := by
  cases v with
  | range s e =>
    refine ⟨⟨16, 3⟩, _, rfl, rfl, rfl, ?_⟩
    have h1 : decodeValV2 profileV2TargetEndian (.range (.int .isize false))
        ((encodeUInt .little 8 s.toNat ++ encodeUInt .little 8 e.toNat).map
          (fun b => AllocByte.init b none)) =
        (match initBytes? ((encodeUInt .little 8 s.toNat ++
            encodeUInt .little 8 e.toNat).map
              (fun b => AllocByte.init b none)) with
          | none => .ok none
          | some raw =>
            .ok (some (.range (UInt64.ofNat (decodeUInt .little (raw.take 8)))
              (UInt64.ofNat (decodeUInt .little (raw.drop 8)))))) := rfl
    have h2 : (encodeUInt .little 8 s.toNat ++
        encodeUInt .little 8 e.toNat).take 8 = encodeUInt .little 8 s.toNat :=
      take_append_length (encodeUInt .little 8 s.toNat) _
    have h3 : (encodeUInt .little 8 s.toNat ++
        encodeUInt .little 8 e.toNat).drop 8 = encodeUInt .little 8 e.toNat :=
      drop_append_length (encodeUInt .little 8 s.toNat) _
    refine h1.trans ?_
    rw [initBytes_map]
    dsimp only
    rw [h2, h3, decode_le8, decode_le8]
  | boxPtr p l => cases l <;> injection h
  | optionVal o => cases o <;> injection h
  | _ => injection h

/-- An array of integers, element by element. -/
theorem codec_chunks (w : IntWidth) (s : Bool) :
    ∀ (vs : List Val),
      checkValUniformV2 (fun v => checkValV2 v (.int w s)) vs = true →
      ∃ bs, encodeValListWith
          (encodeValV2 profileV2TargetEndian (.int w s)) vs = .ok bs ∧
        bs.length = vs.length * (intLayout w).size ∧
        decodeFixedChunks (intLayout w).size
          (decodeValV2 profileV2TargetEndian (.int w s)) vs.length bs =
          .ok (some vs)
  | [], _ => ⟨[], rfl, (Nat.zero_mul _).symm, rfl⟩
  | v :: vs, h => by
    exact match codec_int (bool_and_left h), codec_chunks w s vs
          (bool_and_right h) with
    | ⟨lay, bs, hLay, h1, h2, h3⟩, ⟨rest, h4, h5, h6⟩ => by
      injection hLay with hLay
      subst hLay
      refine ⟨bs ++ rest, ?_, ?_, ?_⟩
      · unfold encodeValListWith
        rw [h1, h4]
      · rw [List.length_append, h2, h5]
        change _ = (vs.length + 1) * _
        rw [Nat.succ_mul, Nat.add_comm]
      · change decodeFixedChunks _ _ (vs.length + 1) _ = _
        unfold decodeFixedChunks
        rw [← h2, take_append_length, drop_append_length, h2, h3, h6]

theorem codec_array {w : IntWidth} {s : Bool} {n : Nat} {v : Val}
    (h : checkValV2 v (.array (.int w s) n) = true) :
    Codec (.array (.int w s) n) v := by
  exact match array_val_inv h with
  | ⟨vs, hv⟩ => by
    subst hv
    have hLen : Nat.beq vs.length n = true := bool_and_left h
    have hn := nat_eq_of_beq hLen
    exact match codec_chunks w s vs (bool_and_right h) with
    | ⟨bs, h1, h2, h3⟩ => by
      rw [hn] at h2 h3
      refine ⟨⟨n * (intLayout w).size, (intLayout w).alignLog2⟩, bs, rfl, ?_,
        h2, ?_⟩
      · rw [encode_array_eq, h, hLen]
        exact h1
      · rw [decode_array_eq, h2, nat_beq_refl, h3]
        rfl

/-! ## Structs -/

theorem codec_field {ty : MirTy} {v : Val} (hc : isCellField ty = true)
    (h : checkValV2 v ty = true) : Codec ty v := by
  cases ty with
  | int w s => exact codec_int h
  | ref mu t =>
    cases t with
    | slice e =>
      cases e with
      | int w s => exact codec_slice h
      | _ => injection hc
    | _ => injection hc
  | _ => injection hc

/-- Encoding fields keeps the length and every window apart from them, and the
result decodes to the fields. -/
theorem codec_fields {sz : Nat} :
    ∀ {offs : List Nat} {tys : List MirTy} {vs : List Val}
      {buf : List AllocByte}, cellFields sz offs tys = true →
      checkValV2List vs tys = true → buf.length = sz →
      ∃ out, encodeStructFieldsV2 profileV2TargetEndian buf offs tys vs =
          .ok out ∧ out.length = sz ∧
        (∀ o n, isApart o n offs tys = true →
          (out.drop o).take n = (buf.drop o).take n) ∧
        decodeStructFieldsV2 profileV2TargetEndian out offs tys =
          .ok (some vs)
  | [], [], [], buf, _, _, hLen =>
    ⟨buf, rfl, hLen, fun _ _ _ => rfl, rfl⟩
  | [], [], _ :: _, _, _, h, _ => by injection h
  | [], _ :: _, _, _, h, _, _ => by injection h
  | _ :: _, [], _, _, h, _, _ => by injection h
  | _ :: _, _ :: _, [], _, _, h, _ => by injection h
  | off :: offs, ty :: tys, v :: vs, buf, hf, hc, hLen => by
    unfold cellFields at hf
    cases hLay : layoutOfTyV2 ty with
    | none => rw [hLay] at hf; injection hf
    | some fl =>
      rw [hLay] at hf
      have h1 := bool_and_left hf
      have h2 := bool_and_left h1
      have hIn : off + fl.size ≤ sz :=
        (nat_ble_iff _ _).mp (bool_and_right h2)
      exact match codec_field (bool_and_left h2) (bool_and_left hc) with
      | ⟨lay, bs, hLay', hEnc, hBs, hDec⟩ => by
        rw [hLay] at hLay'
        injection hLay' with hLay'
        subst hLay'
        have hOff : off ≤ buf.length := by
          rw [hLen]
          exact Nat.le_trans (Nat.le_add_right _ _) hIn
        have hFit : off + bs.length ≤ buf.length := by
          rw [hBs, hLen]
          exact hIn
        have hLen1 : (buf.take off ++ bs ++
            buf.drop (off + bs.length)).length = sz := by
          rw [splice_length hFit]
          exact hLen
        exact match codec_fields (vs := vs)
            (buf := buf.take off ++ bs ++ buf.drop (off + bs.length))
            (bool_and_right hf) (bool_and_right hc) hLen1 with
        | ⟨out, hE, hOut, hWin, hD⟩ => by
          refine ⟨out, ?_, hOut, ?_, ?_⟩
          · rw [encode_fields_eq, hEnc]
            dsimp only
            unfold overwriteBytesAt
            rw [nat_ble_true hFit]
            exact hE
          · intro o n ha
            unfold isApart at ha
            rw [hLay] at ha
            refine (hWin o n (bool_and_right ha)).trans ?_
            refine splice_read_disjoint buf bs hOff ?_
            induction (bool_or_eq_true_iff _ _).mp (bool_and_left ha) with
            | inl h => exact .inl ((nat_ble_iff _ _).mp h)
            | inr h =>
              rw [hBs]
              exact .inr ((nat_ble_iff _ _).mp h)
          · have hW : (out.drop off).take fl.size = bs := by
              refine (hWin off fl.size (bool_and_right h1)).trans ?_
              rw [← hBs]
              exact splice_read_same hOff
            rw [decode_fields_eq, hLay]
            dsimp only
            rw [hW, hDec, hD]

/-- A value of an admitted type survives a store and a load. -/
theorem cell_codec {ty : MirTy} {v : Val} (ht : isCellTy ty = true)
    (h : checkValV2 v ty = true) : Codec ty v := by
  cases ty with
  | int w s => exact codec_int h
  | array e n =>
    cases e with
    | int w s => exact codec_array h
    | _ => injection ht
  | range t =>
    cases t with
    | int w s =>
      cases w <;> cases s <;> first | exact codec_range h | injection ht
    | _ => injection ht
  | struct_ l fs =>
    have hEq : isCellTy (.struct_ l fs) =
        match layoutOfTyV2 (.struct_ l fs) with
        | some lay =>
          Nat.beq lay.size l.size && cellFields l.size l.fieldOffsets fs
        | none => false := rfl
    rw [hEq] at ht
    cases hLay : layoutOfTyV2 (.struct_ l fs) with
    | none => rw [hLay] at ht; injection ht
    | some lay =>
      rw [hLay] at ht
      dsimp only at ht
      have hSz := nat_eq_of_beq (bool_and_left ht)
      cases v with
      | tuple vs =>
        have hRep : (List.replicate l.size AllocByte.uninit).length =
            l.size := List.length_replicate
        exact match codec_fields (vs := vs) (bool_and_right ht) h hRep with
        | ⟨out, hE, hOut, _, hD⟩ => by
          refine ⟨lay, out, hLay, ?_, hOut.trans hSz.symm, ?_⟩
          · rw [encode_struct_eq, h, hLay]
            exact hE
          · rw [decode_struct_eq, hLay]
            dsimp only
            rw [hOut, hSz, nat_beq_refl, hD]
            rfl
      | boxPtr p l => cases l <;> injection h
      | optionVal o => cases o <;> injection h
      | _ => injection h
  | _ => injection ht

/-- A type whose locals the checker lets a body borrow. -/
@[expose] noncomputable def isBorrowable (ty : MirTy) : Bool :=
  (isCellTy ty && !lendsMore ty) &&
    (isSupportedV2PointeeTy ty || isIteratorReceiverV2 ty ||
      isOwnedDataTyV2 ty) &&
    !tyContainsUnsafeCellOrAtomic ty &&
    match layoutOfTyV2 ty with
    | some lay => Nat.blt lay.size isizeMaxBytes
    | none => false

theorem isBorrowable_inv {ty : MirTy} (h : isBorrowable ty = true) :
    isCellTy ty = true ∧
      (isSupportedV2PointeeTy ty || isIteratorReceiverV2 ty ||
        isOwnedDataTyV2 ty) = true ∧
      tyContainsUnsafeCellOrAtomic ty = false ∧
      ∃ lay, layoutOfTyV2 ty = some lay ∧ lay.size < isizeMaxBytes := by
  unfold isBorrowable at h
  have h1 := bool_and_left h
  have h2 := bool_and_left h1
  refine ⟨bool_and_left (bool_and_left h2), bool_and_right h2,
    bool_not_true_eq_false (bool_and_right h1), ?_⟩
  have h3 := bool_and_right h
  cases hLay : layoutOfTyV2 ty with
  | none => rw [hLay] at h3; injection h3
  | some lay =>
    rw [hLay] at h3
    exact ⟨lay, rfl, (nat_blt_iff _ _).mp h3⟩

/-- A local that can be borrowed lends nothing but its place. -/
theorem isBorrowable_plain {ty : MirTy} (h : isBorrowable ty = true) :
    lendsMore ty = false := by
  unfold isBorrowable at h
  exact bool_not_true_eq_false
    (bool_and_right (bool_and_left (bool_and_left (bool_and_left h))))

/-- The shapes of an admitted type. -/
theorem isCellTy_cases {ty : MirTy} (h : isCellTy ty = true) :
    (∃ w s, ty = .int w s) ∨ (∃ w s n, ty = .array (.int w s) n) ∨
      ty = .range (.int .isize false) ∨ ∃ l fs, ty = .struct_ l fs := by
  cases ty with
  | int w s => exact .inl ⟨w, s, rfl⟩
  | array e n =>
    cases e with
    | int w s => exact .inr (.inl ⟨w, s, n, rfl⟩)
    | _ => injection h
  | range t =>
    cases t with
    | int w s =>
      cases w <;> cases s <;>
        first | exact .inr (.inr (.inl rfl)) | injection h
    | _ => injection h
  | struct_ l fs => exact .inr (.inr (.inr ⟨l, fs, rfl⟩))
  | _ => injection h

theorem isUnsized_of_cell {ty : MirTy} (h : isCellTy ty = true) :
    isUnsizedTy ty = false := by
  induction isCellTy_cases h with
  | inl h => exact match h with | ⟨w, s, he⟩ => by subst he; rfl
  | inr h =>
    induction h with
    | inl h => exact match h with | ⟨w, s, n, he⟩ => by subst he; rfl
    | inr h =>
      induction h with
      | inl h => subst h; rfl
      | inr h => exact match h with | ⟨l, fs, he⟩ => by subst he; rfl

theorem checkValV2_cellRef {mu : Mutability} {ty : MirTy} {a : Option AllocId}
    {o : UInt64} (h : isCellTy ty = true) :
    checkValV2 (.ptr ⟨a, o, .isize⟩) (.ref mu ty) = true := by
  induction isCellTy_cases h with
  | inl h => exact match h with | ⟨w, s, he⟩ => by subst he; rfl
  | inr h =>
    induction h with
    | inl h => exact match h with | ⟨w, s, n, he⟩ => by subst he; rfl
    | inr h =>
      induction h with
      | inl h => subst h; rfl
      | inr h => exact match h with | ⟨l, fs, he⟩ => by subst he; rfl

theorem walk_fields (m : MemoryState) (mu : Bool)
    (hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
    (vis : List AllocId) {sz : Nat} :
    ∀ {offs : List Nat} {tys : List MirTy} {vs : List Val},
      cellFields sz offs tys = true → checkValV2List vs tys = true →
      recOwnedWalkListV2 m mu hr none vis tys vs = .ok vis
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => by injection h
  | [], _ :: _, _, h, _ => by injection h
  | _ :: _, [], _, h, _ => by injection h
  | _ :: _, _ :: _, [], _, h => by injection h
  | off :: offs, ty :: tys, v :: vs, hf, hc => by
    unfold cellFields at hf
    cases hLay : layoutOfTyV2 ty with
    | none => rw [hLay] at hf; injection hf
    | some fl =>
      rw [hLay] at hf
      have h1 := bool_and_left (bool_and_left (bool_and_left hf))
      have hv : recOwnedWalkV2 m mu hr none vis ty v = .ok vis := by
        cases ty with
        | int w s => exact walk_int m mu hr vis w s v
        | ref mu' t => cases v <;> rfl
        | _ => injection h1
      change (match recOwnedWalkV2 m mu hr none vis ty v with
        | .error k => Except.error k
        | .ok vis' => recOwnedWalkListV2 m mu hr none vis' tys vs) = _
      rw [hv]
      exact walk_fields m mu hr vis (bool_and_right hf) (bool_and_right hc)

/-- A struct of integers and references is no `String`. -/
theorem cellFields_noBytes {sz : Nat} {offs : List Nat} {tys : List MirTy}
    (h : cellFields sz offs tys = true) : isBytesField tys = false := by
  induction hb : isBytesField tys with
  | false => rfl
  | true =>
    rw [isBytesField_eq hb] at h
    cases offs with
    | nil => injection h
    | cons off offs =>
      unfold cellFields at h
      induction hLay : layoutOfTyV2 (.vec (.int .i8 false)) with
      | none => rw [hLay] at h; injection h
      | some fl =>
        rw [hLay] at h
        injection bool_and_left (bool_and_left (bool_and_left h))

/-- A value of an admitted type owns no memory. -/
theorem walk_cell (m : MemoryState) (mu : Bool)
    (hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
    (vis : List AllocId) {ty : MirTy} {v : Val} (ht : isCellTy ty = true)
    (hc : checkValV2 v ty = true) :
    recOwnedWalkV2 m mu hr none vis ty v = .ok vis := by
  induction isCellTy_cases ht with
  | inl h =>
    exact match h with
    | ⟨w, s, he⟩ => by subst he; exact walk_int m mu hr vis w s v
  | inr h =>
    induction h with
    | inl h =>
      exact match h with
      | ⟨w, s, n, he⟩ => by
        subst he
        exact match array_val_inv hc with
        | ⟨vs, hv⟩ => by
          subst hv
          change (if !Nat.beq vs.length n then Except.error _
            else recAllValsV2 (fun vis' v => recOwnedWalkV2 m mu hr none
              vis' (.int w s) v) vis vs) = _
          rw [show Nat.beq vs.length n = true from bool_and_left hc]
          exact walk_ints m mu hr w s vs vis
    | inr h =>
      induction h with
      | inl h => subst h; cases v <;> rfl
      | inr h =>
        exact match h with
        | ⟨l, fs, he⟩ => by
          subst he
          have hEq : isCellTy (.struct_ l fs) =
              match layoutOfTyV2 (.struct_ l fs) with
              | some lay =>
                Nat.beq lay.size l.size &&
                  cellFields l.size l.fieldOffsets fs
              | none => false := rfl
          rw [hEq] at ht
          cases hLay : layoutOfTyV2 (.struct_ l fs) with
          | none => rw [hLay] at ht; injection ht
          | some lay =>
            rw [hLay] at ht
            cases v with
            | tuple vs =>
              change (if !stringFieldsValidV2 m l fs vs then Except.error _
                else recOwnedWalkListV2 m mu hr none vis fs vs) = _
              rw [stringFields_eq, cellFields_noBytes (bool_and_right ht)]
              cases isString l <;>
                exact walk_fields m mu hr vis (bool_and_right ht) hc
            | boxPtr p l => cases l <;> injection hc
            | optionVal o => cases o <;> injection hc
            | _ => injection hc

/-- A reference to the start of the memory of a local passes the reference
check of the semantics. -/
theorem refValid_cell {m : MemoryState} {rm : Mutability} {ty : MirTy}
    {aid : AllocId} {al : Allocation} {lay : LayoutData} {v : Val}
    (hb : isBorrowable ty = true) (hLay : layoutOfTyV2 ty = some lay)
    (ha : look m aid = some al) (hl : al.live = true)
    (hm : al.mutability = .mut) (hA : al.alignLog2 = lay.alignLog2)
    (hLen : al.bytes.length = lay.size)
    (hDec : decodeValV2 profileV2TargetEndian ty al.bytes = .ok (some v))
    (hc : checkValV2 v ty = true) :
    refValidInMem m rm ty (.ptr ⟨some aid, 0, .isize⟩) = .ok () := by
  exact match isBorrowable_inv hb with
  | ⟨hCell, hSup, hUns, _⟩ => by
    have hSup' : unsupportedSizedRefV2 ty = false := by
      unfold unsupportedSizedRefV2
      revert hSup
      cases isSupportedV2PointeeTy ty <;> cases isIteratorReceiverV2 ty <;>
        cases isOwnedDataTyV2 ty <;> intro h <;>
        first
          | rfl
          | (simp only [Bool.or_true, Bool.true_or]; rfl)
          | injection h
    have hThin : isThinShape ty = true := by
      cases ty <;> first | rfl | injection hCell
    have hf : findAllocation aid m.allocations = some al := ha
    have hAll : (al.bytes.drop 0).take lay.size = al.bytes := by
      rw [← hLen]
      exact take_length al.bytes
    have hIn : isInBounds al 0 lay.size = true := by
      unfold isInBounds
      rw [Nat.zero_add, hLen]
      exact nat_ble_true (Nat.le_refl _)
    have hAl : isAligned al 0 lay.alignLog2 = true := by
      unfold isAligned
      rw [hA, nat_ble_true (Nat.le_refl _), nat_zero_mod]
      rfl
    rw [refValid_ptr hThin m rm aid 0 .isize, hSup', hLay]
    dsimp only
    rw [hf]
    dsimp only
    rw [show (0 : UInt64).toNat = 0 from rfl, hl, hIn, hAl, hm, hUns, hAll,
      hDec]
    simp only [pointeeValid_plain (isBorrowable_plain hb)]
    have hG : (Mutability.beq rm .mut && Nat.blt 0 lay.size &&
        !Mutability.beq Mutability.mut .mut) = false := by
      cases Mutability.beq rm .mut <;> cases Nat.blt 0 lay.size <;> rfl
    rw [hG]
    have hw := walk_cell m (Mutability.beq rm .mut)
      (recOwnedValidAtV2 m (Mutability.beq rm .mut)
        (m.allocations.length + 1)) [aid] hCell hc
    change (match recOwnedWalkV2 m (Mutability.beq rm .mut)
        (recOwnedValidAtV2 m (Mutability.beq rm .mut)
          (m.allocations.length + 1)) none [aid] ty v with
      | .ok _ => Except.ok ()
      | .error k => Except.error k) = _
    rw [hw]

end Anneal.AutoV2
