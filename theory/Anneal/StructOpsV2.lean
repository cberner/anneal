-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Stdlib.Clone
public import Anneal.VecOpsV2

public section

namespace Anneal.StructOpsV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.VecFrameV2
open Anneal.CallSummaryV2 Anneal.LoopInvV2 Anneal.VecBufV2 Anneal.VecOpsV2
open Anneal.MirWp.V2Memory.Internal

/-!
# Derived Impls on Structs with a `Vec` Field (`Anneal.StructOpsV2`)

A derived `clone`, `eq`, or `cmp` borrows each field of its argument and passes
the reference to the impl of the field's type, which capture records as a
`StructuralOp` when the field owns memory. For fields of integers, `bool`, and
`Vec` or `Option<Vec>` of integers, this module proves that each of these steps
succeeds when the reference to the struct is valid.

- `StructAtV2` is what a valid reference to a struct says about its bytes
  (`structAt_of_refValid`). `borrow_field` borrows a field through it, and
  `load_field` and `read_field` read one.
- `VecLikeV2` is a valid `Vec` of integers or `Option` of one. `clone_vecLike`
  clones a field that holds one, and `compare_refs` compares two.
- `TwoFieldsV2` puts these together for a struct that has such a field first
  and a `usize` or `bool` field second (`twoFields_of_refValid`), and
  `return_twoFields` lets a function return one.
-/

/-! ## Fields of a struct behind a reference -/

/-- The walk over the owned buffers of the fields `ts : vs` of a value that a
reference refers to. -/
@[expose] def FieldsWalkV2 (m : MemoryState) (isMut : Bool)
    (vis : List AllocId) (ts : List MirTy) (vs : List Val) : Prop :=
  ∃ vis', recOwnedWalkListV2 m isMut
    (recOwnedValidAtV2 m isMut (m.allocations.length + 1)) none vis ts vs =
      .ok vis'

/-- How a struct decodes. Rewriting with this equation, which holds by `rfl`,
avoids the generated lemmas of `decodeValV2`, whose proofs use `Quot.sound`. -/
theorem decode_struct (l : StructLayout) (fs : List MirTy)
    (bytes : List AllocByte) :
    decodeValV2 profileV2TargetEndian (.struct_ l fs) bytes =
      match layoutOfTyV2 (.struct_ l fs) with
      | none => .error .unsupported
      | some lay =>
        if (!Nat.beq bytes.length lay.size) = true then
          .error .unsupported
        else
          match decodeStructFieldsV2 profileV2TargetEndian bytes l.fieldOffsets
              fs with
          | .error k => .error k
          | .ok none => .ok none
          | .ok (some vs) => .ok (some (.tuple vs)) := rfl

/-- How the first field of a struct decodes. -/
theorem decode_field (bytes : List AllocByte) (off : Nat) (offs : List Nat)
    (t : MirTy) (ts : List MirTy) :
    decodeStructFieldsV2 profileV2TargetEndian bytes (off :: offs) (t :: ts) =
      match layoutOfTyV2 t with
      | none => .error .unsupported
      | some fl =>
        match decodeValV2 profileV2TargetEndian t
              ((bytes.drop off).take fl.size),
            decodeStructFieldsV2 profileV2TargetEndian bytes offs ts with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok none, _ => .ok none
        | _, .ok none => .ok none
        | .ok (some v), .ok (some vs) => .ok (some (v :: vs)) := rfl

/-- The struct at `p` is in the allocation `a` with id `aid`, and its fields
are `vs`. -/
structure StructAtV2 (m : MemoryState) (isMut : Bool) (l : StructLayout)
    (fs : List MirTy) (lay : LayoutData) (p : PtrVal) (aid : AllocId)
    (a : Allocation) (vs : List Val) : Prop where
  id : p.allocId = some aid
  acc : AccV2 m isMut aid p.offsetBytes.toNat lay.size lay.alignLog2 a
  fields : decodeStructFieldsV2 profileV2TargetEndian
    ((a.bytes.drop p.offsetBytes.toNat).take lay.size) l.fieldOffsets fs =
      .ok (some vs)
  walk : FieldsWalkV2 m isMut [aid] fs vs

/-- A valid reference to a struct, other than a `String`, whose bytes must also
be UTF-8. -/
theorem structAt_of_refValid {m : MemoryState} {r : Mutability}
    {l : StructLayout} {fs : List MirTy} {lay : LayoutData} {p : PtrVal}
    (h : refValidInMem m r (.struct_ l fs) (.ptr p) = .ok ())
    (hLay : layoutOfTyV2 (.struct_ l fs) = some lay)
    (hPos : Nat.blt 0 lay.size = true)
    (hNoCell : tyContainsUnsafeCellOrAtomic (.struct_ l fs) = false)
    (hOwned : isOwnedDataTyV2 (.struct_ l fs) = true := by rfl)
    (hNoString : ∀ vs, stringFieldsValidV2 m l fs vs = true :=
      by exact fun _ => rfl) :
    ∃ aid a vs, StructAtV2 m (Mutability.beq r .mut) l fs lay p aid a vs := by
  have hPt : unsupportedSizedRefV2 (.struct_ l fs) = false := by
    unfold unsupportedSizedRefV2
    rw [hOwned, Bool.or_true]
    exact Bool.and_false _
  have view : isByteViewV2 (.struct_ l fs) = false := by
    cases fs with
    | nil => rfl
    | cons t _ => cases t <;> first | rfl | cases hOwned
  rw [refValidInMem_ptr_eq m r _ p rfl rfl] at h
  unfold refPtrBody at h
  rw [iteF _ (show isCursorOption (.struct_ l fs) = false from rfl),
    iteF _ (show isKeyEnumReceiverV2 (.struct_ l fs) = false from rfl),
    iteF _ hPt] at h
  rw [hLay] at h
  dsimp only at h
  cases hP : p.allocId with
  | none =>
    rw [hP] at h
    dsimp only at h
    rw [hPos, Bool.or_true] at h
    cases h
  | some aid =>
    rw [hP] at h
    dsimp only at h
    cases hF : findAllocation aid m.allocations with
    | none => rw [hF] at h; cases h
    | some a =>
      rw [hF] at h
      dsimp only at h
      let ⟨hG, h⟩ := of_err_ite h
      let ⟨hM, h⟩ := of_err_ite h
      rw [hNoCell, iteF false rfl] at h
      let ⟨hG1, hAl⟩ := or_false_of hG
      let ⟨hLv, hBd⟩ := or_false_of hG1
      have hBd' : p.offsetBytes.toNat + lay.size ≤ a.bytes.length :=
        Nat.le_of_ble_eq_true (not_false_true hBd)
      have hAcc : AccV2 m (Mutability.beq r .mut) aid p.offsetBytes.toNat
          lay.size lay.alignLog2 a := by
        refine ⟨hF, not_false_true hLv, ?_, hBd', not_false_true hAl⟩
        intro hMut
        rw [hMut, hPos] at hM
        exact mut_eq (not_false_true hM)
      rw [decode_struct, hLay] at h
      dsimp only at h
      rw [list_drop_take_len _ _ _ hBd', Anneal.InitLemmas.nat_beq_refl,
        iteF (!true) rfl] at h
      cases hD : decodeStructFieldsV2 profileV2TargetEndian
          ((a.bytes.drop p.offsetBytes.toNat).take lay.size) l.fieldOffsets
          fs with
      | error k => rw [hD] at h; cases h
      | ok o =>
        rw [hD] at h
        cases o with
        | none => cases h
        | some vs =>
          dsimp only at h
          rw [view, iteF false rfl] at h
          cases loans : keyBufferLoansV2 m (.struct_ l fs) (.tuple vs)
          · rw [loans] at h; cases h
          rw [loans] at h
          refine ⟨aid, a, vs, hP, hAcc, hD, ?_⟩
          unfold FieldsWalkV2
          change (match (if !stringFieldsValidV2 m l fs vs then
                Except.error FaultKind.undefined
              else recOwnedWalkListV2 m (Mutability.beq r .mut)
                (recOwnedValidAtV2 m (Mutability.beq r .mut)
                  (m.allocations.length + 1)) none [aid] fs vs) with
            | .ok _ => (Except.ok () : Except FaultKind Unit)
            | .error k => Except.error k) = _ at h
          rw [hNoString vs, iteF (!true) rfl] at h
          cases hW : recOwnedWalkListV2 m (Mutability.beq r .mut)
              (recOwnedValidAtV2 m (Mutability.beq r .mut)
                (m.allocations.length + 1)) none [aid] fs vs with
          | error k => rw [hW] at h; cases h
          | ok vis' => exact ⟨vis', rfl⟩

theorem fields_cons {bytes : List AllocByte} {off : Nat} {offs : List Nat}
    {t : MirTy} {ts : List MirTy} {vs : List Val}
    (h : decodeStructFieldsV2 profileV2TargetEndian bytes (off :: offs)
      (t :: ts) = .ok (some vs)) :
    ∃ fl v vs', vs = v :: vs' ∧ layoutOfTyV2 t = some fl ∧
      decodeValV2 profileV2TargetEndian t ((bytes.drop off).take fl.size) =
        .ok (some v) ∧
      decodeStructFieldsV2 profileV2TargetEndian bytes offs ts =
        .ok (some vs') := by
  rw [decode_field] at h
  cases hL : layoutOfTyV2 t with
  | none => rw [hL] at h; cases h
  | some fl =>
    rw [hL] at h
    dsimp only at h
    cases hV : decodeValV2 profileV2TargetEndian t
        ((bytes.drop off).take fl.size) with
    | error k => rw [hV] at h; cases h
    | ok ov =>
      cases hR : decodeStructFieldsV2 profileV2TargetEndian bytes offs ts with
      | error k => rw [hV, hR] at h; cases ov <;> cases h
      | ok ovs =>
        rw [hV, hR] at h
        cases ov with
        | none => cases h
        | some v =>
          cases ovs with
          | none => cases h
          | some vs' =>
            cases h
            exact ⟨fl, v, vs', rfl, rfl, hV, rfl⟩

theorem fields_nil {bytes : List AllocByte} {vs : List Val}
    (h : decodeStructFieldsV2 profileV2TargetEndian bytes [] [] =
      .ok (some vs)) : vs = [] := by
  cases h
  rfl

/-- The first field of a walk is a `Vec` of integers. -/
theorem walk_vec {m : MemoryState} {isMut : Bool} {w : IntWidth} {s : Bool}
    {vis : List AllocId} {ts : List MirTy} {v : Val} {vs : List Val}
    (h : FieldsWalkV2 m isMut vis (.vec (.int w s) :: ts) (v :: vs)) :
    ∃ b c n, v = .vec b c n ∧ Nat.blt c.toNat isizeMaxBytes = true ∧
      IntBufV2 m isMut w b c n ∧
      (∀ x, b.allocId = some x → allocIdListContains x vis = false) ∧
      FieldsWalkV2 m isMut (visEnter b vis) ts vs := by
  let ⟨visN, h⟩ := h
  change (match recOwnedWalkV2 m isMut
      (recOwnedValidAtV2 m isMut (m.allocations.length + 1)) none vis
      (.vec (.int w s)) v with
    | .error k => Except.error k
    | .ok vis1 => recOwnedWalkListV2 m isMut
      (recOwnedValidAtV2 m isMut (m.allocations.length + 1)) none vis1 ts
      vs) = _ at h
  cases hW : recOwnedWalkV2 m isMut
      (recOwnedValidAtV2 m isMut (m.allocations.length + 1)) none vis
      (.vec (.int w s)) v with
  | error k => rw [hW] at h; cases h
  | ok vis1 =>
    rw [hW] at h
    cases v with
    | vec b c n =>
      let ⟨hC, hB, hN, hV⟩ := vecWalk_inv hW
      subst hV
      exact ⟨b, c, n, rfl, hC, hB, hN, visN, h⟩
    | _ => cases hW

/-- A pointer to the field at offset `off` of the struct at `p`. -/
@[expose] def fieldPtr (p : PtrVal) (off : Nat) : PtrVal :=
  { p with offsetBytes := UInt64.ofNat (p.offsetBytes.toNat + off) }

theorem mod_add {a b k : Nat} (ha : Nat.beq (Nat.mod a k) 0 = true)
    (hb : Nat.beq (Nat.mod b k) 0 = true) :
    Nat.beq (Nat.mod (a + b) k) 0 = true := by
  have hB : k * Nat.div b k + Nat.mod b k = b := Nat.div_add_mod b k
  rw [show Nat.mod b k = 0 from Nat.eq_of_beq_eq_true hb, Nat.add_zero] at hB
  rw [← hB, show Nat.mod (a + k * Nat.div b k) k = Nat.mod a k from
    Nat.add_mul_mod_self_left a k (Nat.div b k)]
  exact ha

/-- An offset aligned to `2 ^ b` is aligned to any smaller power of two. -/
theorem mod_pow_le {x a b : Nat} (hLe : a ≤ b)
    (h : Nat.beq (Nat.mod x (Nat.pow 2 b)) 0 = true) :
    Nat.beq (Nat.mod x (Nat.pow 2 a)) 0 = true := by
  have hX : Nat.pow 2 b * Nat.div x (Nat.pow 2 b) + Nat.mod x (Nat.pow 2 b) =
      x := Nat.div_add_mod x (Nat.pow 2 b)
  rw [show Nat.mod x (Nat.pow 2 b) = 0 from Nat.eq_of_beq_eq_true h,
    Nat.add_zero] at hX
  have hP := Anneal.InitLemmas.nat_pow_add 2 a (b - a)
  rw [Nat.add_sub_of_le hLe] at hP
  rw [← hX, hP, Nat.mul_assoc,
    show ∀ y, Nat.mod (Nat.pow 2 a * y) (Nat.pow 2 a) = 0 from
      Nat.mul_mod_right (Nat.pow 2 a)]
  rfl

/-- The bytes of a field of a struct can be accessed through a pointer to it. -/
theorem AccV2.field {m : MemoryState} {isMut : Bool} {aid : AllocId}
    {p : PtrVal} {lay fl : LayoutData} {a : Allocation} {off : Nat}
    (h : AccV2 m isMut aid p.offsetBytes.toNat lay.size lay.alignLog2 a)
    (hOff : off + fl.size ≤ lay.size)
    (hLe : Nat.ble fl.alignLog2 lay.alignLog2 = true)
    (hAl : Nat.beq (Nat.mod off (Nat.pow 2 fl.alignLog2)) 0 = true)
    (hLt : a.bytes.length < Nat.pow 2 64) :
    (fieldPtr p off).offsetBytes.toNat = p.offsetBytes.toNat + off ∧
      AccV2 m isMut aid (fieldPtr p off).offsetBytes.toNat fl.size
        fl.alignLog2 a := by
  have hB := h.bounds
  have hOffB : p.offsetBytes.toNat + off + fl.size ≤ a.bytes.length := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hOff _) hB
  have hEq : (fieldPtr p off).offsetBytes.toNat = p.offsetBytes.toNat + off :=
    ofNat_toNat (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right _ _) hOffB) hLt)
  refine ⟨hEq, h.find, h.live, h.mutOk, by rw [hEq]; exact hOffB, ?_⟩
  have hA := h.aligned
  unfold isAligned at hA
  unfold isAligned
  rw [hEq, mod_add (mod_pow_le (Nat.le_of_ble_eq_true hLe)
      (Anneal.InitLemmas.bool_and_right hA)) hAl,
    ble_of_le (Nat.le_trans (Nat.le_of_ble_eq_true hLe)
      (Nat.le_of_ble_eq_true (Anneal.InitLemmas.bool_and_left hA)))]
  rfl

/-- The bytes of a field within the bytes of its struct. -/
theorem field_bytes {L : List AllocByte} {base off n size : Nat}
    (h : off + n ≤ size) :
    (((L.drop base).take size).drop off).take n =
      (L.drop (base + off)).take n := by
  rw [list_take_drop, list_drop_drop,
    list_take_take_le _ _ _ (Nat.le_sub_of_add_le (by
      rw [Nat.add_comm]; exact h))]

/-! ## Borrowing and reading a field -/

/-- `&(*_k).f` of a valid reference to a struct is the pointer to the field,
if that is a valid reference. In a captured body the hypotheses about types
hold by `rfl`. -/
theorem borrow_field {bl : List MirTy} {locals : List LocalSlot}
    {m : MemoryState} {vt : List VTableDesc} {k : LocalId} {i : Nat}
    {fTy : MirTy} {l : StructLayout} {fs : List MirTy} {lay : LayoutData}
    {p : PtrVal} {aid : AllocId} {a : Allocation} {vs : List Val} {off : Nat}
    {isMut : Bool} (h : StructAtV2 m isMut l fs lay p aid a vs)
    (hRef : refValidInMem m .shared fTy (.ptr (fieldPtr p off)) = .ok ())
    (hW : p.width = .isize)
    (hTy : Trusted.MirSemantics.getElem? bl k =
      some (.ref .shared (.struct_ l fs)))
    (hSlot : Trusted.MirSemantics.getElem? locals k =
      some (.immediate (some (.ptr p))))
    (hLay : layoutOfTyV2 (.struct_ l fs) = some lay)
    (hProj : projectMemoryLayoutV2 (.struct_ l fs) [.field i fTy] =
      .ok (fTy, off))
    (hAl : pathIsUnderAlignedV2 (.ref .shared (.struct_ l fs))
      [.deref, .field i fTy] = false) :
    evalRvalueV2 bl locals m (.ref .shared fTy)
      (.ref .shared ⟨k, [.deref, .field i fTy]⟩) vt =
        .ok (.ptr (fieldPtr p off), locals, m) := by
  have hAddr : placeAddrV2 bl locals m true k [.deref, .field i fTy] =
      .ok (fTy, .shared, fieldPtr p off, locals, m) := by
    unfold placeAddrV2
    rw [hTy, hSlot]
    dsimp only
    rw [iteF (isUnsizedTy (.struct_ l fs)) rfl, hLay, hProj, h.id]
    dsimp only
    rw [h.acc.find]
    dsimp only
    refine stepF ?_ ?_
    · rw [h.acc.live, h.acc.aligned]
      unfold isInBounds
      rw [ble_of_le h.acc.bounds]
      rfl
    · unfold fieldPtr
      rw [← h.id, ← hW]
  change (match (.ok [.deref, .field i fTy] :
      Except FaultKind (List ProjectionElem)) with
    | .error k => Except.error k
    | .ok projs' =>
      let baseTy := (Trusted.MirSemantics.getElem? bl k).getD .unsupported
      if pathIsUnderAlignedV2 baseTy projs' = true then _
      else _) = _
  dsimp only
  rw [hTy]
  refine stepF hAl (stepF rfl (stepF rfl ?_))
  rw [hAddr]
  dsimp only
  refine stepF rfl (stepF (by rw [tyBeq]; rfl) ?_)
  rw [hRef]

/-- The value of a field, loaded from memory. -/
theorem load_field {m : MemoryState} {isMut : Bool} {l : StructLayout}
    {fs : List MirTy} {lay fl : LayoutData} {p : PtrVal} {aid : AllocId}
    {a : Allocation} {vs : List Val} {fTy : MirTy} {off : Nat} {v : Val}
    (h : StructAtV2 m isMut l fs lay p aid a vs)
    (hDec : decodeValV2 profileV2TargetEndian fTy
      ((((a.bytes.drop p.offsetBytes.toNat).take lay.size).drop off).take
        fl.size) = .ok (some v))
    (hFl : layoutOfTyV2 fTy = some fl) (hOff : off + fl.size ≤ lay.size)
    (hLe : Nat.ble fl.alignLog2 lay.alignLog2 = true)
    (hAl : Nat.beq (Nat.mod off (Nat.pow 2 fl.alignLog2)) 0 = true)
    (hLt : a.bytes.length < Nat.pow 2 64) :
    loadIndirectV2 m fTy ⟨aid, p.offsetBytes.toNat + off⟩ = .ok (some v) := by
  let ⟨hEq, hAcc⟩ := AccV2.field h.acc hOff hLe hAl hLt
  rw [hEq] at hAcc
  unfold loadIndirectV2
  rw [hFl]
  dsimp only
  rw [hAcc.read]
  rw [field_bytes hOff] at hDec
  exact hDec

/-- The field `(*_k).f` of a valid reference to a struct. -/
theorem readPlace_field {bl : List MirTy} {locals : List LocalSlot}
    {m : MemoryState} {k : LocalId} {i : Nat}
    {fTy : MirTy} {l : StructLayout} {fs : List MirTy} {lay fl : LayoutData}
    {p : PtrVal} {aid : AllocId} {a : Allocation} {vs : List Val} {off : Nat}
    {isMut : Bool} {r : Mutability} {v : Val}
    (h : StructAtV2 m isMut l fs lay p aid a vs)
    (hLoad : loadIndirectV2 m fTy ⟨aid, p.offsetBytes.toNat + off⟩ =
      .ok (some v))
    (hFl : layoutOfTyV2 fTy = some fl) (hOff : off + fl.size ≤ lay.size)
    (hLt : a.bytes.length < Nat.pow 2 64)
    (hTy : Trusted.MirSemantics.getElem? bl k =
      some (.ref r (.struct_ l fs)))
    (hSlot : Trusted.MirSemantics.getElem? locals k =
      some (.immediate (some (.ptr p))))
    (hLay : layoutOfTyV2 (.struct_ l fs) = some lay)
    (hProj : projectMemoryLayoutV2 (.struct_ l fs) [.field i fTy] =
      .ok (fTy, off))
    (hAl : underAlignedPlaceAlignV2 (.rawPtr .shared (.struct_ l fs))
      [.deref, .field i fTy] = none) :
    readPlaceV2 bl locals m false ⟨k, [.deref, .field i fTy]⟩ =
      .ok (fTy, some v, locals, m) := by
  have hOffLt : Nat.blt (p.offsetBytes.toNat + off) (Nat.pow 2 64) = true := by
    refine ble_of_le (Nat.lt_of_le_of_lt ?_ hLt)
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans
      (Nat.le_add_right _ _) hOff) _) h.acc.bounds
  unfold readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  change readDerefProjectedV2 locals m true (.struct_ l fs)
    (.immediate (some (.ptr p))) [.field i fTy] = _
  unfold readDerefProjectedV2
  rw [iteF (isUnsizedTy (.struct_ l fs)) rfl, hLay]
  dsimp only
  rw [hProj]
  dsimp only
  rw [hFl]
  dsimp only
  rw [h.id]
  dsimp only
  rw [h.acc.find]
  dsimp only
  refine stepF ?_ ?_
  · rw [h.acc.live, h.acc.aligned, hOffLt]
    unfold isInBounds
    rw [ble_of_le h.acc.bounds]
    cases Nat.blt 0 fl.size <;> rfl
  · unfold loadPlaceLeafAtV2
    rw [hAl]
    dsimp only
    rw [hLoad]

/-- `copy (*_k).f` of a valid reference to a struct. -/
theorem read_field {bl : List MirTy} {locals : List LocalSlot}
    {m : MemoryState} {vt : List VTableDesc} {k : LocalId} {i : Nat}
    {fTy : MirTy} {l : StructLayout} {fs : List MirTy} {lay fl : LayoutData}
    {p : PtrVal} {aid : AllocId} {a : Allocation} {vs : List Val} {off : Nat}
    {isMut : Bool} {r : Mutability} {v : Val}
    (h : StructAtV2 m isMut l fs lay p aid a vs)
    (hLoad : loadIndirectV2 m fTy ⟨aid, p.offsetBytes.toNat + off⟩ =
      .ok (some v))
    (hFl : layoutOfTyV2 fTy = some fl) (hOff : off + fl.size ≤ lay.size)
    (hLt : a.bytes.length < Nat.pow 2 64)
    (hTy : Trusted.MirSemantics.getElem? bl k =
      some (.ref r (.struct_ l fs)))
    (hSlot : Trusted.MirSemantics.getElem? locals k =
      some (.immediate (some (.ptr p))))
    (hLay : layoutOfTyV2 (.struct_ l fs) = some lay)
    (hProj : projectMemoryLayoutV2 (.struct_ l fs) [.field i fTy] =
      .ok (fTy, off))
    (hAl : underAlignedPlaceAlignV2 (.rawPtr .shared (.struct_ l fs))
      [.deref, .field i fTy] = none) :
    evalRvalueV2 bl locals m fTy (.use (.copy ⟨k, [.deref, .field i fTy]⟩))
      vt = .ok (v, locals, m) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [readPlace_field h hLoad hFl hOff hLt hTy hSlot hLay hProj hAl]
  dsimp only
  rw [tyBeq]
  rfl

/-! ## `Vec` and `Option<Vec>` values -/

/-- `v` is a value of the type `t`, which is a `Vec` of integers or an `Option`
of one, with a valid buffer. `ids` lists the allocation of the buffer. -/
inductive VecLikeV2 (m : MemoryState) (isMut : Bool) (w : IntWidth)
    (s : Bool) : MirTy → Val → List AllocId → Prop where
  | vec {b : PtrVal} {c n : UInt64} (h : IntBufV2 m isMut w b c n) :
      VecLikeV2 m isMut w s (.vec (.int w s)) (.vec b c n) (visEnter b [])
  | optNone : VecLikeV2 m isMut w s (.option (.vec (.int w s)))
      (.optionVal none) []
  | optSome {b : PtrVal} {c n : UInt64} (h : IntBufV2 m isMut w b c n) :
      VecLikeV2 m isMut w s (.option (.vec (.int w s)))
        (.optionVal (some (.vec b c n))) (visEnter b [])

/-- The types of `VecLikeV2`. -/
inductive VecLikeTyV2 (w : IntWidth) (s : Bool) : MirTy → Prop where
  | vec : VecLikeTyV2 w s (.vec (.int w s))
  | option : VecLikeTyV2 w s (.option (.vec (.int w s)))

theorem layout_vecLike {w : IntWidth} {s : Bool} {t : MirTy}
    (h : VecLikeTyV2 w s t) : layoutOfTyV2 t = some ⟨24, 3⟩ := by
  cases h <;> rfl

theorem visEnter_append (b : PtrVal) (vis : List AllocId) :
    visEnter b vis = visEnter b [] ++ vis := by
  unfold visEnter
  cases b.allocId <;> rfl

theorem contains_visEnter {b : PtrVal} {x : AllocId}
    (h : allocIdListContains x (visEnter b []) = true) :
    b.allocId = some x := by
  unfold visEnter at h
  cases hB : b.allocId with
  | none => rw [hB] at h; cases h
  | some y =>
    rw [hB] at h
    dsimp only at h
    unfold allocIdListContains at h
    cases (Anneal.InitLemmas.bool_or_eq_true_iff _ _).mp h with
    | inl hE => rw [Nat.eq_of_beq_eq_true hE]
    | inr hN => cases hN

/-- The walk over a `Vec` or an `Option` of one: its value has a valid buffer
that was not visited before. -/
theorem vecLike_of_walk {m : MemoryState} {isMut : Bool}
    {heapRec : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    {w : IntWidth} {s : Bool} {t : MirTy} {vis vis' : List AllocId} {v : Val}
    (hT : VecLikeTyV2 w s t)
    (h : recOwnedWalkV2 m isMut heapRec none vis t v = .ok vis') :
    ∃ ids, VecLikeV2 m isMut w s t v ids ∧ vis' = ids ++ vis ∧
      ∀ x, allocIdListContains x ids = true →
        allocIdListContains x vis = false := by
  cases hT with
  | vec =>
    cases v with
    | vec b c n =>
      let ⟨_, hB, hN, hV⟩ := vecWalk_inv h
      exact ⟨_, .vec hB, hV.trans (visEnter_append b vis),
        fun x hx => hN x (contains_visEnter hx)⟩
    | _ => cases h
  | option =>
    cases v with
    | optionVal o =>
      cases o with
      | none =>
        cases h
        exact ⟨[], .optNone, rfl, fun x hx => by cases hx⟩
      | some i =>
        cases i with
        | vec b c n =>
          let ⟨_, hB, hN, hV⟩ := vecWalk_inv (heapRec := heapRec) h
          exact ⟨_, .optSome hB, hV.trans (visEnter_append b vis),
            fun x hx => hN x (contains_visEnter hx)⟩
        | _ => cases h
    | _ => cases h

/-- The converse of `vecLike_of_walk`. -/
theorem walk_of_vecLike {m : MemoryState} {isMut : Bool}
    {heapRec : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    {w : IntWidth} {s : Bool} {t : MirTy} {vis ids : List AllocId} {v : Val}
    (h : VecLikeV2 m isMut w s t v ids)
    (hN : ∀ x, allocIdListContains x ids = true →
      allocIdListContains x vis = false) :
    recOwnedWalkV2 m isMut heapRec none vis t v = .ok (ids ++ vis) := by
  have hC : ∀ {b : PtrVal}, (∀ x, allocIdListContains x (visEnter b []) =
      true → allocIdListContains x vis = false) →
      ∀ x, b.allocId = some x → allocIdListContains x vis = false := by
    intro b hN x hx
    refine hN x ?_
    unfold visEnter
    rw [hx]
    dsimp only
    unfold allocIdListContains
    rw [Anneal.InitLemmas.nat_beq_refl]
    rfl
  cases h with
  | vec hB =>
    rw [vecWalk_ok s hB (hC hN), visEnter_append]
  | optNone => rfl
  | optSome hB =>
    change recOwnedWalkV2 m isMut heapRec none vis (.vec (.int w s))
      (.vec _ _ _) = _
    rw [vecWalk_ok s hB (hC hN), visEnter_append]

theorem VecLikeV2.framed {W : AllocId → Prop} {m m' : MemoryState}
    {isMut : Bool} {w : IntWidth} {s : Bool} {t : MirTy} {v : Val}
    {ids : List AllocId} (h : VecLikeV2 m isMut w s t v ids)
    (hFr : FramedV2 W m m')
    (hN : ∀ x, allocIdListContains x ids = true → ¬ W x) :
    VecLikeV2 m' isMut w s t v ids := by
  have hC : ∀ {b : PtrVal}, (∀ x, allocIdListContains x (visEnter b []) =
      true → ¬ W x) → ∀ x, b.allocId = some x → ¬ W x := by
    intro b hN x hx
    refine hN x ?_
    unfold visEnter
    rw [hx]
    dsimp only
    unfold allocIdListContains
    rw [Anneal.InitLemmas.nat_beq_refl]
    rfl
  cases h with
  | vec hB => exact .vec (hB.framed hFr (hC hN))
  | optNone => exact .optNone
  | optSome hB => exact .optSome (hB.framed hFr (hC hN))

/-- A field of such a type, given the bytes of its struct: the pointer to it is
a valid reference, through which its value can be read. -/
theorem vecLike_field {m : MemoryState} {l : StructLayout} {fs : List MirTy}
    {lay : LayoutData} {p : PtrVal} {aid : AllocId} {a : Allocation}
    {vs : List Val} {w : IntWidth} {s : Bool} {t : MirTy} {off : Nat}
    {v : Val} {ids : List AllocId} (hT : VecLikeTyV2 w s t)
    (h : StructAtV2 m false l fs lay p aid a vs)
    (hDec : decodeValV2 profileV2TargetEndian t
      ((((a.bytes.drop p.offsetBytes.toNat).take lay.size).drop off).take 24) =
        .ok (some v))
    (hV : VecLikeV2 m false w s t v ids)
    (hN : allocIdListContains aid ids = false)
    (hOff : off + 24 ≤ lay.size) (hLe : Nat.ble 3 lay.alignLog2 = true)
    (hAl : Nat.beq (Nat.mod off 8) 0 = true)
    (hLt : a.bytes.length < Nat.pow 2 64) :
    refValidInMem m .shared t (.ptr (fieldPtr p off)) = .ok () ∧
      readOwnedRefV2 m t (fieldPtr p off) = .ok v := by
  let ⟨hEq, hAcc⟩ := AccV2.field (fl := ⟨24, 3⟩) h.acc hOff hLe hAl hLt
  have hLay := layout_vecLike hT
  have hDec' : decodeValV2 profileV2TargetEndian t
      ((a.bytes.drop (fieldPtr p off).offsetBytes.toNat).take 24) =
        .ok (some v) := by
    rw [field_bytes hOff] at hDec
    rw [hEq]
    exact hDec
  have hId : (fieldPtr p off).allocId = some aid := h.id
  have hWalk := walk_of_vecLike (vis := [aid]) (heapRec :=
    recOwnedValidAtV2 m false (m.allocations.length + 1)) hV (fun x hx => by
      refine contains_ne (fun hE => ?_)
      rw [hE, hN] at hx
      cases hx)
  have hRef : refValidInMem m .shared t (.ptr (fieldPtr p off)) = .ok () := by
    rw [refValidInMem_ptr_eq m .shared t _ (by cases hT <;> rfl)
      (by cases hT <;> rfl)]
    unfold refPtrBody
    refine stepF (by cases hT <;> rfl) ?_
    rw [hLay, hId]
    dsimp only
    rw [hAcc.find]
    dsimp only
    refine stepF (by cases hT <;> rfl) (stepF (by cases hT <;> rfl)
      (stepF ?_ (stepF rfl (stepF (by cases hT <;> rfl) ?_))))
    · rw [hAcc.live, hAcc.aligned]
      unfold isInBounds
      rw [ble_of_le hAcc.bounds]
      rfl
    · rw [hDec']
      cases hT <;> exact valid_of_walk hWalk
  refine ⟨hRef, ?_⟩
  unfold readOwnedRefV2
  rw [iteF _ (show (isUnsizedTy t || !isOwnedDataTyV2 t) = false from by
    cases hT <;> rfl), hRef, hId]
  dsimp only
  unfold loadIndirectV2
  rw [hLay]
  dsimp only
  rw [hAcc.read]
  dsimp only
  rw [hDec']

/-! ## Structural operations on these types -/

/-- Cloning a `Vec` or an `Option` of one makes a new buffer. -/
theorem cloneVal_vecLike {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {s copies : Bool} {t : MirTy} {v : Val} {ids : List AllocId}
    (hF : FreshV2 m) (hV : VecLikeV2 m isMut w s t v ids) :
    ∃ v' m' ids', cloneValV2 copies m t v = .ok (v', m') ∧
      VecLikeV2 m' true w s t v' ids' ∧ FramedV2 (fun _ => False) m m' ∧
      FreshV2 m' := by
  have hVec : ∀ {b : PtrVal} {c n : UInt64}, IntBufV2 m isMut w b c n →
      ∃ b' c' n' m', cloneValV2 copies m (.vec (.int w s)) (.vec b c n) =
          .ok (.vec b' c' n', m') ∧ IntBufV2 m' true w b' c' n' ∧
        FramedV2 (fun _ => False) m m' ∧ FreshV2 m' := by
    intro b c n hB
    have hS : n.toNat * w.byteSize < isizeMaxBytes :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hB.len_le) hB.size_lt
    let ⟨q, m', hC, hNew⟩ := cloneBuf_int s copies
      (f := fun m' v' => cloneValV2 copies m' (.int w s) v') hF hS
      (fun m1 hFr => (hB.framed hFr (fun _ _ hN => hN)).readElems
        (Nat.le_of_eq (Nat.zero_add _)))
    let ⟨b', c', n', hE, hB', _, _⟩ := hNew.shape
    refine ⟨b', c', n', m', ?_, hB', hNew.framed, hNew.fresh hF⟩
    change (match layoutOfTyV2 (.int w s) with
      | none => Except.error FaultKind.unsupported
      | some lay =>
        match cloneBufV2 copies
            (fun m' v' => cloneValV2 copies m' (.int w s) v') m (.int w s) lay b
            n.toNat with
        | .error k => Except.error k
        | .ok (p, m1) => Except.ok (exactVecV2 lay p n.toNat, m1)) = _
    rw [layout_int]
    dsimp only
    rw [hC]
    dsimp only
    rw [hE]
  cases hV with
  | vec hB =>
    let ⟨_, _, _, m', hE, hB', hFr, hF'⟩ := hVec hB
    exact ⟨_, m', _, hE, .vec hB', hFr, hF'⟩
  | optNone => exact ⟨_, m, _, rfl, .optNone, fun _ _ h _ => h, hF⟩
  | optSome hB =>
    let ⟨b', c', n', m', hE, hB', hFr, hF'⟩ := hVec hB
    refine ⟨.optionVal (some (.vec b' c' n')), m', _, ?_, .optSome hB', hFr,
      hF'⟩
    change (match cloneValV2 copies m (.vec (.int w s)) (.vec _ _ _) with
      | .error k => Except.error k
      | .ok (v1, m1) => Except.ok (Val.optionVal (some v1), m1)) = _
    rw [hE]

/-- `Clone::clone` of a field of such a type. -/
theorem clone_vecLike {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {s copies : Bool} {t : MirTy} {v : Val} {ids : List AllocId} {p : PtrVal}
    (hF : FreshV2 m) (hV : VecLikeV2 m isMut w s t v ids)
    (hRd : readOwnedRefV2 m t p = .ok v) :
    ∃ v' m', execCoreCallOpWithMemOutcome m (.structural (.clone t copies))
        [(.ref .shared t, .ptr p)] t = .ok v' m' ∧
      (∃ ids', VecLikeV2 m' true w s t v' ids') ∧
      FramedV2 (fun _ => False) m m' ∧ FreshV2 m' := by
  let ⟨v', m', ids', hE, hV', hFr, hF'⟩ :=
    cloneVal_vecLike (copies := copies) hF hV
  refine ⟨v', m', ?_, ⟨ids', hV'⟩, hFr, hF'⟩
  change (if (!MirTy.beq t t || !MirTy.beq t t) = true
    then CoreCallOutcome.fault .unsupported
    else CoreCallOutcome.ofExcept (evalStructuralClone m t copies p)) = _
  rw [tyBeq, iteF (!true || !true) rfl]
  unfold evalStructuralClone
  rw [hRd]
  dsimp only
  rw [hE]
  rfl

/-- Two integers of the same type compare. -/
theorem cmp_int (m : MemoryState) {w : IntWidth} {s : Bool} {x y : Val}
    (hX : checkValV2 x (.int w s) = true)
    (hY : checkValV2 y (.int w s) = true) :
    ∃ o, structCmpV2 m (.int w s) x y = .ok o := by
  let ⟨a, hA, _⟩ := checkValV2_int_iff.mp hX
  let ⟨b, hB, _⟩ := checkValV2_int_iff.mp hY
  subst hA
  subst hB
  have hE : evalBinOp .cmp (.scalar ⟨w, s, a⟩) (.scalar ⟨w, s, b⟩) =
      .ok (.ordering (cmpOrderingOfInt (decodeScalar ⟨w, s, a⟩)
        (decodeScalar ⟨w, s, b⟩))) := by
    unfold evalBinOp
    dsimp only
    refine stepF rfl (stepF ?_ rfl)
    rw [widthBeq, beq_self_eq_true]
    rfl
  refine ⟨cmpOrderingOfInt (decodeScalar ⟨w, s, a⟩) (decodeScalar ⟨w, s, b⟩),
    ?_⟩
  change (match evalBinOp .cmp (.scalar ⟨w, s, a⟩) (.scalar ⟨w, s, b⟩) with
    | .ok (.ordering o) => Except.ok o
    | .ok _ => Except.error FaultKind.unsupported
    | .error k => Except.error k) = _
  rw [hE]

theorem cmpVals_int (m : MemoryState) {w : IntWidth} {s : Bool} :
    ∀ {xs ys : List Val}, (∀ x, x ∈ xs → checkValV2 x (.int w s) = true) →
      (∀ y, y ∈ ys → checkValV2 y (.int w s) = true) →
      ∃ o, cmpValsV2 (fun x y => structCmpV2 m (.int w s) x y) xs ys = .ok o
  | [], [], _, _ => ⟨_, rfl⟩
  | [], _ :: _, _, _ => ⟨_, rfl⟩
  | _ :: _, [], _, _ => ⟨_, rfl⟩
  | x :: xs, y :: ys, hX, hY => by
    let ⟨o, hO⟩ := cmp_int m (hX x (.head _)) (hY y (.head _))
    let ⟨o', hO'⟩ := cmpVals_int m (fun z hz => hX z (.tail _ hz))
      (fun z hz => hY z (.tail _ hz))
    change ∃ o, (match structCmpV2 m (.int w s) x y with
      | .ok .equal => cmpValsV2 (fun x y => structCmpV2 m (.int w s) x y) xs ys
      | res => res) = _
    rw [hO]
    cases o with
    | equal => exact ⟨o', hO'⟩
    | less => exact ⟨_, rfl⟩
    | greater => exact ⟨_, rfl⟩

/-- Two values of such a type compare. -/
theorem cmpVal_vecLike {m : MemoryState} {i1 i2 : Bool} {w : IntWidth}
    {s : Bool} {t : MirTy} {v1 v2 : Val} {ids1 ids2 : List AllocId}
    (h1 : VecLikeV2 m i1 w s t v1 ids1) (h2 : VecLikeV2 m i2 w s t v2 ids2) :
    ∃ o, structCmpV2 m t v1 v2 = .ok o := by
  have hVec : ∀ {b1 b2 : PtrVal} {c1 c2 n1 n2 : UInt64},
      IntBufV2 m i1 w b1 c1 n1 → IntBufV2 m i2 w b2 c2 n2 →
      ∃ o, structCmpV2 m (.vec (.int w s)) (.vec b1 c1 n1) (.vec b2 c2 n2) =
        .ok o := by
    intro b1 b2 c1 c2 n1 n2 hB1 hB2
    let ⟨es1, hE1, _, hA1⟩ := hB1.elems s
    let ⟨es2, hE2, _, hA2⟩ := hB2.elems s
    let ⟨o, hO⟩ := cmpVals_int m hA1 hA2
    refine ⟨o, ?_⟩
    change cmpBufsV2 (fun x y => structCmpV2 m (.int w s) x y) m (.int w s) b1
      n1.toNat b2 n2.toNat = _
    unfold cmpBufsV2
    rw [hE1, hE2]
    exact hO
  cases h1 with
  | vec hB1 =>
    cases h2 with
    | vec hB2 => exact hVec hB1 hB2
  | optNone =>
    cases h2 with
    | optNone => exact ⟨_, rfl⟩
    | optSome _ => exact ⟨_, rfl⟩
  | optSome hB1 =>
    cases h2 with
    | optNone => exact ⟨_, rfl⟩
    | optSome hB2 => exact hVec hB1 hB2

/-- Reading an argument of a comparison. -/
theorem readCmpArg_ref {m : MemoryState} {w : IntWidth} {s : Bool} {t : MirTy}
    {p : PtrVal} {v : Val} (hT : VecLikeTyV2 w s t ∨ t = .bool)
    (hRd : readOwnedRefV2 m t p = .ok v) :
    readCmpArgV2 m t (.ref .shared t, .ptr p) = .ok v := by
  have hE : readCmpArgV2 m t (.ref .shared t, .ptr p) =
      if (!MirTy.beq t t) = true then .error .unsupported
      else readOwnedRefV2 m t p := by
    cases hT with
    | inl h => cases h <;> rfl
    | inr h => subst h; rfl
  rw [hE, tyBeq]
  exact hRd

/-- `Ord::cmp` and `PartialEq::eq` of two fields whose values compare. -/
theorem compare_refs {m : MemoryState} {w : IntWidth} {s : Bool} {t : MirTy}
    {p1 p2 : PtrVal} {v1 v2 : Val} {o : OrderingVal}
    (hT : VecLikeTyV2 w s t ∨ t = .bool)
    (hR1 : readOwnedRefV2 m t p1 = .ok v1)
    (hR2 : readOwnedRefV2 m t p2 = .ok v2)
    (hC : structCmpV2 m t v1 v2 = .ok o) :
    execCoreCallOpWithMemOutcome m (.structural (.cmp t))
        [(.ref .shared t, .ptr p1), (.ref .shared t, .ptr p2)] .ordering =
          .ok (.ordering o) m ∧
      ∃ b, execCoreCallOpWithMemOutcome m (.structural (.eq t false))
        [(.ref .shared t, .ptr p1), (.ref .shared t, .ptr p2)] .bool =
          .ok (.bool b) m := by
  have hE : evalStructuralCmp m t (.ref .shared t, .ptr p1)
      (.ref .shared t, .ptr p2) = .ok o := by
    unfold evalStructuralCmp
    rw [readCmpArg_ref hT hR1, readCmpArg_ref hT hR2]
    exact hC
  refine ⟨?_, ?_⟩
  · change (match evalStructuralCmp m t (.ref .shared t, .ptr p1)
        (.ref .shared t, .ptr p2) with
      | .error k => CoreCallOutcome.fault k
      | .ok o => .ok (.ordering o) m) = _
    rw [hE]
  · change ∃ b, execStructuralOpOutcome m (.eq t false)
        [(.ref .shared t, .ptr p1), (.ref .shared t, .ptr p2)] .bool = _
    unfold execStructuralOpOutcome
    dsimp only
    rw [hE]
    cases o <;> exact ⟨_, rfl⟩

/-! ## A `Vec`-like field and a plain one -/

/-- The types of the plain second field, with their layouts. -/
inductive PlainTyV2 : MirTy → LayoutData → Prop where
  | usize : PlainTyV2 (.int .isize false) ⟨8, 3⟩
  | bool : PlainTyV2 .bool ⟨1, 0⟩

theorem layout_plain {u : MirTy} {fl : LayoutData} (h : PlainTyV2 u fl) :
    layoutOfTyV2 u = some fl := by
  cases h <;> rfl

theorem constLit_bool {bits : BitVec 128} {v : Val}
    (h : evalConstLit .bool (.scalar bits) = .ok v) : ∃ b, v = .bool b := by
  change (if (truncateBits .i8 bits != bits) = true then
      Except.error FaultKind.unsupported
    else if (UInt8.ofNat (truncateBits .i8 bits).toNat == 0) = true then
      Except.ok (Val.bool false)
    else if (UInt8.ofNat (truncateBits .i8 bits).toNat == 1) = true then
      Except.ok (Val.bool true)
    else Except.error FaultKind.undefined) = _ at h
  let ⟨_, h⟩ := of_err_ite h
  cases h2 : (UInt8.ofNat (truncateBits .i8 bits).toNat == 0) with
  | true => rw [h2] at h; cases h; exact ⟨_, rfl⟩
  | false =>
    rw [h2] at h
    cases h3 : (UInt8.ofNat (truncateBits .i8 bits).toNat == 1) with
    | true => rw [h3] at h; cases h; exact ⟨_, rfl⟩
    | false => rw [h3] at h; cases h

/-- Decoding a plain field gives a value of its type. -/
theorem decode_plain {u : MirTy} {fl : LayoutData} {bytes : List AllocByte}
    {x : Val} (h : PlainTyV2 u fl) (hLen : bytes.length = fl.size)
    (hD : decodeValV2 profileV2TargetEndian u bytes = .ok (some x)) :
    checkValV2 x u = true := by
  cases h with
  | usize => exact decodeInt_check hLen hD
  | bool =>
    change (if (!Nat.beq bytes.length 1) = true then
        Except.error FaultKind.unsupported
      else match initBytes? bytes with
        | none => Except.ok none
        | some raw =>
          match evalConstLit .bool (.scalar (BitVec.ofNat 128
              (decodeUInt profileV2TargetEndian raw))) with
          | .ok v => Except.ok (some v)
          | .error k => Except.error k) = _ at hD
    let ⟨_, hD⟩ := of_err_ite hD
    cases hI : initBytes? bytes with
    | none => rw [hI] at hD; cases hD
    | some raw =>
      rw [hI] at hD
      dsimp only at hD
      cases hE : evalConstLit .bool (.scalar (BitVec.ofNat 128
          (decodeUInt profileV2TargetEndian raw))) with
      | error k => rw [hE] at hD; cases hD
      | ok v =>
        rw [hE] at hD
        cases hD
        let ⟨b, hB⟩ := constLit_bool hE
        rw [hB]
        rfl

theorem walk_of_plain {m : MemoryState} {isMut : Bool}
    {heapRec : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    {vis : List AllocId} {u : MirTy} {fl : LayoutData} (x : Val)
    (h : PlainTyV2 u fl) :
    recOwnedWalkV2 m isMut heapRec none vis u x = .ok vis := by
  cases h <;> rfl

/-- What a valid reference `p` to a struct with a `Vec`-like field of type `t`
at offset 0 and a plain field of type `u` at offset 24 says about their values
`v` and `x`. -/
structure TwoFieldsV2 (m : MemoryState) (w : IntWidth) (s : Bool)
    (l : StructLayout) (t u : MirTy) (fl : LayoutData) (p : PtrVal)
    (aid : AllocId) (a : Allocation) (v x : Val) (ids : List AllocId) :
    Prop where
  vecTy : VecLikeTyV2 w s t
  plainTy : PlainTyV2 u fl
  whole : StructAtV2 m false l [t, u] ⟨32, 3⟩ p aid a [v, x]
  first : decodeValV2 profileV2TargetEndian t
    ((((a.bytes.drop p.offsetBytes.toNat).take 32).drop 0).take 24) =
      .ok (some v)
  second : decodeValV2 profileV2TargetEndian u
    ((((a.bytes.drop p.offsetBytes.toNat).take 32).drop 24).take fl.size) =
      .ok (some x)
  value : VecLikeV2 m false w s t v ids
  other : allocIdListContains aid ids = false
  len : a.bytes.length < Nat.pow 2 64

theorem twoFields_of_refValid {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {t u : MirTy} {fl : LayoutData} {p : PtrVal}
    (hT : VecLikeTyV2 w s t) (hU : PlainTyV2 u fl)
    (hOffs : l.fieldOffsets = [0, 24])
    (hLay : layoutOfTyV2 (.struct_ l [t, u]) = some ⟨32, 3⟩)
    (hLen : ∀ aid a, findAllocation aid m.allocations = some a →
      a.bytes.length < Nat.pow 2 64)
    (h : refValidInMem m .shared (.struct_ l [t, u]) (.ptr p) = .ok ()) :
    ∃ aid a v x ids, TwoFieldsV2 m w s l t u fl p aid a v x ids := by
  let ⟨aid, a, vs, hAt⟩ := structAt_of_refValid h hLay rfl
    (by cases hT <;> cases hU <;> rfl) (by cases hT <;> cases hU <;> rfl)
    (fun _ => by cases hT <;> first | rfl | (cases w <;> cases s <;> rfl))
  have hF := hAt.fields
  rw [hOffs] at hF
  let ⟨fl1, v, vs1, hVs, hL1, hD1, hF1⟩ := fields_cons hF
  let ⟨fl2, x, vs2, hVs1, hL2, hD2, hF2⟩ := fields_cons hF1
  cases fields_nil hF2
  subst hVs1
  subst hVs
  cases (layout_vecLike hT).symm.trans hL1
  cases (layout_plain hU).symm.trans hL2
  let ⟨vis', hW⟩ := hAt.walk
  cases hE : recOwnedWalkV2 m false
      (recOwnedValidAtV2 m false (m.allocations.length + 1)) none [aid] t v with
  | error k =>
    change (match recOwnedWalkV2 m false
        (recOwnedValidAtV2 m false (m.allocations.length + 1)) none [aid] t
        v with
      | .error k => Except.error k
      | .ok vis1 => recOwnedWalkListV2 m false
        (recOwnedValidAtV2 m false (m.allocations.length + 1)) none vis1 [u]
        [x]) = _ at hW
    rw [hE] at hW
    cases hW
  | ok vis1 =>
    let ⟨ids, hV, _, hN⟩ := vecLike_of_walk hT hE
    refine ⟨aid, a, v, x, ids, hT, hU, hAt, hD1, hD2, hV, ?_, hLen _ _
      hAt.acc.find⟩
    cases hC : allocIdListContains aid ids with
    | false => rfl
    | true => exact nomatch (contains_self aid).symm.trans (hN aid hC)

/-- A change to other allocations keeps the reference and the field values. -/
theorem TwoFieldsV2.framed {m m' : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {t u : MirTy} {fl : LayoutData} {p : PtrVal}
    {aid : AllocId} {a : Allocation} {v x : Val} {ids : List AllocId}
    (h : TwoFieldsV2 m w s l t u fl p aid a v x ids)
    (hFr : FramedV2 (fun _ => False) m m') :
    TwoFieldsV2 m' w s l t u fl p aid a v x ids := by
  have hV := h.value.framed hFr (fun _ _ hN => hN)
  refine ⟨h.vecTy, h.plainTy, ⟨h.whole.id, h.whole.acc.frame ?_,
    h.whole.fields, ⟨ids ++ [aid], ?_⟩⟩, h.first, h.second, hV, h.other, h.len⟩
  · exact sameAt_of_framed hFr h.whole.acc.find (fun hN => hN)
  · change (match recOwnedWalkV2 m' false
        (recOwnedValidAtV2 m' false (m'.allocations.length + 1)) none [aid] t
        v with
      | .error k => Except.error k
      | .ok vis1 => recOwnedWalkListV2 m' false
        (recOwnedValidAtV2 m' false (m'.allocations.length + 1)) none vis1 [u]
        [x]) = _
    rw [walk_of_vecLike hV (fun x hx => contains_ne (fun hE => by
      rw [hE, h.other] at hx
      cases hx))]
    change (match recOwnedWalkV2 m' false
        (recOwnedValidAtV2 m' false (m'.allocations.length + 1)) none
        (ids ++ [aid]) u x with
      | .error k => Except.error k
      | .ok vis1 => recOwnedWalkListV2 m' false
        (recOwnedValidAtV2 m' false (m'.allocations.length + 1)) none vis1 []
        []) = _
    rw [walk_of_plain x h.plainTy]
    rfl

/-- The first field through its own reference. -/
theorem TwoFieldsV2.first_ok {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {t u : MirTy} {fl : LayoutData} {p : PtrVal}
    {aid : AllocId} {a : Allocation} {v x : Val} {ids : List AllocId}
    (h : TwoFieldsV2 m w s l t u fl p aid a v x ids) :
    refValidInMem m .shared t (.ptr (fieldPtr p 0)) = .ok () ∧
      readOwnedRefV2 m t (fieldPtr p 0) = .ok v :=
  vecLike_field h.vecTy h.whole h.first h.value h.other
    (Nat.le_of_ble_eq_true rfl) rfl rfl h.len

theorem plain_fits {u : MirTy} {fl : LayoutData} (h : PlainTyV2 u fl) :
    24 + fl.size ≤ 32 ∧ Nat.ble fl.alignLog2 3 = true ∧
      Nat.beq (Nat.mod 24 (Nat.pow 2 fl.alignLog2)) 0 = true := by
  cases h <;> exact ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl⟩

/-- The second field through its own reference and in place. -/
theorem TwoFieldsV2.second_ok {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {t u : MirTy} {fl : LayoutData} {p : PtrVal}
    {aid : AllocId} {a : Allocation} {v x : Val} {ids : List AllocId}
    (h : TwoFieldsV2 m w s l t u fl p aid a v x ids) :
    refValidInMem m .shared u (.ptr (fieldPtr p 24)) = .ok () ∧
      loadIndirectV2 m u ⟨aid, p.offsetBytes.toNat + 24⟩ = .ok (some x) ∧
      loadIndirectV2 m u ⟨aid, (fieldPtr p 24).offsetBytes.toNat⟩ =
        .ok (some x) ∧
      checkValV2 x u = true := by
  let ⟨hOff, hLe, hMod⟩ := plain_fits h.plainTy
  have hLay := layout_plain h.plainTy
  let ⟨hEq, hAcc⟩ := AccV2.field (fl := fl) h.whole.acc hOff hLe hMod h.len
  have hLoad := load_field h.whole h.second hLay hOff hLe hMod h.len
  have hDec : decodeValV2 profileV2TargetEndian u
      ((a.bytes.drop (fieldPtr p 24).offsetBytes.toNat).take fl.size) =
        .ok (some x) := by
    have hD := h.second
    rw [field_bytes hOff] at hD
    rw [hEq]
    exact hD
  refine ⟨?_, hLoad, by rw [hEq]; exact hLoad, decode_plain h.plainTy
    (list_drop_take_len _ _ _ hAcc.bounds) hDec⟩
  have hId : (fieldPtr p 24).allocId = some aid := h.whole.id
  have hP := h.plainTy
  rw [refValidInMem_ptr_eq m .shared u _ (by cases hP <;> rfl)
    (by cases hP <;> rfl)]
  unfold refPtrBody
  refine stepF (by cases hP <;> rfl) ?_
  rw [hLay, hId]
  dsimp only
  rw [hAcc.find]
  dsimp only
  refine stepF (by cases hP <;> rfl) (stepF (by cases hP <;> rfl)
    (stepF ?_ (stepF rfl (stepF (by cases hP <;> rfl) ?_))))
  · rw [hAcc.live, hAcc.aligned]
    unfold isInBounds
    rw [ble_of_le hAcc.bounds]
    rfl
  · rw [hDec]
    have view : isByteViewV2 u = false := by cases hP <;> rfl
    have loans : keyBufferLoansV2 m u x = .ok [] := by cases hP <;> rfl
    dsimp only
    rw [view, loans]
    exact valid_of_walk (walk_of_plain x hP)

/-- `Clone::clone` of the second field. -/
theorem TwoFieldsV2.clone_second {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {t u : MirTy} {fl : LayoutData} {p : PtrVal}
    {aid : AllocId} {a : Allocation} {v x : Val} {ids : List AllocId}
    (h : TwoFieldsV2 m w s l t u fl p aid a v x ids) :
    execCoreCallOpWithMemOutcome m (.scalarClone u)
      [(.ref .shared u, .ptr (fieldPtr p 24))] u = .ok x m := by
  have hP := h.plainTy
  have hId : (fieldPtr p 24).allocId = some aid := h.whole.id
  exact Stdlib.Clone.coreCall_scalarClone_outcome_eq (by cases hP <;> rfl) hId
    h.second_ok.2.2.1

/-- `Ord::cmp` of two references to integers. -/
theorem compare_ints {m : MemoryState} {w : IntWidth} {s : Bool}
    {q1 q2 : PtrVal} {aid1 aid2 : AllocId} {x1 x2 : Val}
    (h1 : q1.allocId = some aid1) (h2 : q2.allocId = some aid2)
    (hL1 : loadIndirectV2 m (.int w s) ⟨aid1, q1.offsetBytes.toNat⟩ =
      .ok (some x1))
    (hL2 : loadIndirectV2 m (.int w s) ⟨aid2, q2.offsetBytes.toNat⟩ =
      .ok (some x2))
    (hC1 : checkValV2 x1 (.int w s) = true)
    (hC2 : checkValV2 x2 (.int w s) = true) :
    ∃ o, execCoreCallOpWithMemOutcome m (.refIntOrdCmp w s)
      [(.ref .shared (.int w s), .ptr q1), (.ref .shared (.int w s), .ptr q2)]
      .ordering = .ok (.ordering o) m := by
  let ⟨a, hA, _⟩ := checkValV2_int_iff.mp hC1
  let ⟨b, hB, _⟩ := checkValV2_int_iff.mp hC2
  subst hA
  subst hB
  have hE : evalBinOp .cmp (.scalar ⟨w, s, a⟩) (.scalar ⟨w, s, b⟩) =
      .ok (.ordering (cmpOrderingOfInt (decodeScalar ⟨w, s, a⟩)
        (decodeScalar ⟨w, s, b⟩))) := by
    unfold evalBinOp
    dsimp only
    refine stepF rfl (stepF ?_ rfl)
    rw [widthBeq, beq_self_eq_true]
    rfl
  have hR1 : loadIntRefV2 m w s q1 = .ok (.scalar ⟨w, s, a⟩) := by
    unfold loadIntRefV2
    rw [h1]
    dsimp only
    rw [hL1]
  have hR2 : loadIntRefV2 m w s q2 = .ok (.scalar ⟨w, s, b⟩) := by
    unfold loadIntRefV2
    rw [h2]
    dsimp only
    rw [hL2]
  refine ⟨cmpOrderingOfInt (decodeScalar ⟨w, s, a⟩) (decodeScalar ⟨w, s, b⟩),
    ?_⟩
  change CoreCallOutcome.ofExcept (if (!IntWidth.beq w w || !IntWidth.beq w w ||
      !(s == s) || !(s == s) || !MirTy.beq .ordering .ordering) = true then
      Except.error FaultKind.unsupported
    else match loadIntRefV2 m w s q1, loadIntRefV2 m w s q2 with
      | .error k, _ => Except.error k
      | _, .error k => Except.error k
      | .ok v1, .ok v2 =>
        match evalBinOp .cmp v1 v2 with
        | .error k => Except.error k
        | .ok res => Except.ok (res, m)) = _
  rw [widthBeq, beq_self_eq_true, iteF (!true || !true || !true || !true ||
    !MirTy.beq .ordering .ordering) rfl, hR1, hR2]
  dsimp only
  rw [hE]
  rfl

/-- Two `bool` values compare. -/
theorem cmp_bool (m : MemoryState) {x y : Val}
    (hX : checkValV2 x .bool = true) (hY : checkValV2 y .bool = true) :
    ∃ o, structCmpV2 m .bool x y = .ok o := by
  let ⟨a, hA⟩ := checkValV2_bool_iff.mp hX
  let ⟨b, hB⟩ := checkValV2_bool_iff.mp hY
  subst hA
  subst hB
  cases a <;> cases b <;> exact ⟨_, rfl⟩

/-! ## Returned structs -/

/-- The type check of a `Vec`-like value with valid buffers. -/
theorem check_vecLike {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {s : Bool} {t : MirTy} {v : Val} {ids : List AllocId}
    (h : VecLikeV2 m isMut w s t v ids) : checkValV2 v t = true := by
  have hVec : ∀ {b : PtrVal} {c n : UInt64}, IntBufV2 m isMut w b c n →
      checkValV2 (.vec b c n) (.vec (.int w s)) = true := fun hB =>
    checkValV2_vec_iff.mpr
      ⟨_, _, _, rfl, hB.width, Nat.le_of_ble_eq_true hB.cap_lt⟩
  cases h with
  | vec hB => exact hVec hB
  | optNone => rfl
  | optSome hB => exact hVec hB

theorem refsValid_vecLike {m : MemoryState} {w : IntWidth} {s : Bool}
    {t : MirTy} {v : Val} {ids : List AllocId}
    (h : VecLikeV2 m true w s t v ids) : refsValidInMem m t v = true := by
  cases h with
  | vec hB => exact refsValid_vec s hB
  | optNone => rfl
  | optSome hB => exact refsValid_vec s hB

theorem plain_shape {u : MirTy} {fl : LayoutData} {x : Val}
    (h : PlainTyV2 u fl) (hX : checkValV2 x u = true) :
    (∃ a, x = .scalar a) ∨ ∃ b, x = .bool b := by
  cases h with
  | usize =>
    let ⟨_, hA, _⟩ := checkValV2_int_iff.mp hX
    exact .inl ⟨_, hA⟩
  | bool => exact .inr (checkValV2_bool_iff.mp hX)

/-- A `Vec`-like value next to a plain one can be returned. -/
theorem return_twoFields {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {t u : MirTy} {fl : LayoutData} {v x : Val}
    {ids : List AllocId} (cm : CallerMemory) (hU : PlainTyV2 u fl)
    (hV : VecLikeV2 m true w s t v ids) (hX : checkValV2 x u = true) :
    checkValV2 (.tuple [v, x]) (.struct_ l [t, u]) = true ∧
      refsStayInCallerMem cm (.struct_ l [t, u]) (.tuple [v, x]) = true ∧
      refsValidInMem m (.struct_ l [t, u]) (.tuple [v, x]) = true ∧
      spansPairwiseDisjoint (valueAccessSpans m (.struct_ l [t, u])
        (.tuple [v, x])) = true := by
  have hBuf : ∀ (b : PtrVal) (c : UInt64), spansPairwiseDisjoint
      (ownedBufAccessSpansWithMut true (.int w s) b c ++ []) = true := by
    intro b c
    unfold ownedBufAccessSpansWithMut
    rw [layout_int]
    cases b.allocId with
    | none => rfl
    | some a =>
      dsimp only
      cases Nat.beq (c.toNat * (intLayout w).size) 0 <;> rfl
  have hC := check_vecLike hV
  have hR := refsValid_vecLike hV
  have hShape := plain_shape hU hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (checkValV2 v t && (checkValV2 x u && true)) = true
    rw [hC, hX]
    rfl
  · cases hShape with
    | inl h => let ⟨_, h⟩ := h; subst h; cases hV <;> cases hU <;> rfl
    | inr h => let ⟨_, h⟩ := h; subst h; cases hV <;> cases hU <;> rfl
  · change (refsValidInMem m t v && (refsValidInMem m u x && true)) = true
    rw [hR]
    cases hShape with
    | inl h => let ⟨_, h⟩ := h; subst h; cases hU <;> rfl
    | inr h => let ⟨_, h⟩ := h; subst h; cases hU <;> rfl
  · cases hShape with
    | inl h =>
      let ⟨_, h⟩ := h
      subst h
      cases hV with
      | vec hB => cases hU <;> exact hBuf _ _
      | optNone => cases hU <;> rfl
      | optSome hB => cases hU <;> exact hBuf _ _
    | inr h =>
      let ⟨_, h⟩ := h
      subst h
      cases hV with
      | vec hB => cases hU <;> exact hBuf _ _
      | optNone => cases hU <;> rfl
      | optSome hB => cases hU <;> exact hBuf _ _

/-- Building a struct from its fields. -/
theorem aggregate_ok {bl : List MirTy} {locals locals1 : List LocalSlot}
    {m : MemoryState} {vt : List VTableDesc} {l : StructLayout}
    {fs : List MirTy} {ops : List Operand} {ta : List (MirTy × Val)}
    {vs : List Val} (hCk : checkValV2 (.tuple vs) (.struct_ l fs) = true)
    (hArgs : evalArgOperandsV2 bl locals m ops = .ok (ta, locals1, m))
    (hVals : argValues ta = vs) (hTys : typedArgsMatchV2 ta fs = true) :
    evalRvalueV2 bl locals m (.struct_ l fs)
      (.aggregateStruct (.struct_ l fs) ops) vt =
        .ok (.tuple vs, locals1, m) := by
  subst hVals
  have hCk' : checkValV2List (argValues ta) fs = true := hCk
  unfold evalRvalueV2
  dsimp only
  rw [tyBeq, iteF (!true) rfl, hArgs]
  dsimp only
  rw [hTys, hCk']
  rfl

/-! ## Functions of references to such structs -/

/-- `twoFields_of_refValid` for the arguments of a function. -/
theorem entry_twoFields {body : Body} {q : Query} {w : IntWidth} {s : Bool}
    {l : StructLayout} {t u : MirTy} {fl : LayoutData} {p : PtrVal}
    (hV : ValidEntryArgsV2 body q) (hT : VecLikeTyV2 w s t)
    (hU : PlainTyV2 u fl) (hOffs : l.fieldOffsets = [0, 24])
    (hLay : layoutOfTyV2 (.struct_ l [t, u]) = some ⟨32, 3⟩)
    (h : refValidInMem (entryMemoryWithCaller q.callerMem) .shared
      (.struct_ l [t, u]) (.ptr p) = .ok ()) :
    ∃ aid a v x ids, TwoFieldsV2 (entryMemoryWithCaller q.callerMem) w s l t u
      fl p aid a v x ids :=
  twoFields_of_refValid hT hU hOffs hLay
    (fun _ _ hF => entryMemoryWithCaller_bytes_lt
      q.callerMem hV.1 hF) h

/-- The values `vs` can be passed to a function whose parameters have the types
`ts`. -/
structure CallArgsV2 (m : MemoryState) (ts : List MirTy) (vs : List Val) :
    Prop where
  check : checkArgsMatchV2 vs ts = true
  refs : refsValidInMemList m ts vs = true
  spans : spansPairwiseDisjoint (valueAccessSpansList m ts vs) = true

/-- `entry_ref` for a function of two shared references. `CallArgsV2` lets the
function pass both on. -/
theorem entry_refs {prog : Program} {id : DefId} {body : Body} {q : Query}
    {pt : MirTy} (hV : ValidEntryArgsV2 body q)
    (hAdm : BodyStaticAdmittedV2 prog body = true)
    (hBody : Trusted.MirSemantics.getElem? prog.bodies id = some body)
    (hTys : (body.locals.drop 1).take body.argumentCount =
      [.ref .shared pt, .ref .shared pt])
    (hNoRaw : tyListHasRawPtrV2 [.ref .shared pt, .ref .shared pt] = false)
    (hSized : isUnsizedTy pt = false)
    (hNotFmt : (MirTy.beq pt .fmtFormatter && Mutability.beq .shared .shared) =
      false) :
    ∃ p1 p2, checkValV2 (.ptr p1) (.ref .shared pt) = true ∧
      checkValV2 (.ptr p2) (.ref .shared pt) = true ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared pt (.ptr p1) =
        .ok () ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared pt (.ptr p2) =
        .ok () ∧
      CallArgsV2 (entryMemoryWithCaller q.callerMem)
        [.ref .shared pt, .ref .shared pt] [.ptr p1, .ptr p2] ∧
      initStateV2 (entryProgForBody prog id) q = .ok (stateV2
        (frameV2 id 0 0 (initLocalsLoop body [.ptr p1, .ptr p2] 0 body.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
  let ⟨p1, rest, hQ, hC1, hR1, hRest, hRefs, hD, hInit⟩ :=
    entry_ref hV hAdm hBody hTys hNoRaw hSized hNotFmt
  let ⟨y, hY, hC2⟩ := checkArgsMatchV2_singleton_inv hRest
  subst hY
  let ⟨p2, hP, _⟩ := (checkValV2_ref_sized_iff hSized hNotFmt).mp hC2
  subst hP
  let ⟨_, _, hBoth, _⟩ := hV
  rw [hTys, hQ] at hBoth
  refine ⟨p1, p2, hC1, hC2, hR1,
    refValid_of_refsValid (Anneal.InitLemmas.bool_and_left hRefs),
    ⟨?_, hBoth, hD⟩, hInit⟩
  change (checkValV2 (.ptr p1) (.ref .shared pt) &&
    checkArgsMatchV2 [.ptr p2] [.ref .shared pt]) = true
  rw [hC1, hRest]
  rfl

theorem width_of_check {r : Mutability} {pt : MirTy} {p : PtrVal}
    (hSized : isUnsizedTy pt = false)
    (hNotFmt : (MirTy.beq pt .fmtFormatter && Mutability.beq r .shared) =
      false) (hC : checkValV2 (.ptr p) (.ref r pt) = true) :
    p.width = .isize := by
  let ⟨_, hP, hW⟩ := (checkValV2_ref_sized_iff hSized hNotFmt).mp hC
  cases hP
  exact hW

theorem check_fieldPtr {t : MirTy} {p : PtrVal} (off : Nat)
    (hW : p.width = .isize) (hSized : isUnsizedTy t = false)
    (hNotFmt : (MirTy.beq t .fmtFormatter && Mutability.beq .shared .shared) =
      false) : checkValV2 (.ptr (fieldPtr p off)) (.ref .shared t) = true :=
  (checkValV2_ref_sized_iff hSized hNotFmt).mpr ⟨_, rfl, hW⟩

/-! ## Comparing two such structs -/

/-- `Ord::cmp` and `PartialEq::eq` of the first fields. -/
theorem TwoFieldsV2.compare_first {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {t u : MirTy} {fl : LayoutData} {p1 p2 : PtrVal}
    {aid1 aid2 : AllocId} {a1 a2 : Allocation} {v1 v2 x1 x2 : Val}
    {ids1 ids2 : List AllocId}
    (h1 : TwoFieldsV2 m w s l t u fl p1 aid1 a1 v1 x1 ids1)
    (h2 : TwoFieldsV2 m w s l t u fl p2 aid2 a2 v2 x2 ids2) :
    (∃ o, execCoreCallOpWithMemOutcome m (.structural (.cmp t))
      [(.ref .shared t, .ptr (fieldPtr p1 0)),
        (.ref .shared t, .ptr (fieldPtr p2 0))] .ordering =
          .ok (.ordering o) m) ∧
      ∃ b, execCoreCallOpWithMemOutcome m (.structural (.eq t false))
        [(.ref .shared t, .ptr (fieldPtr p1 0)),
          (.ref .shared t, .ptr (fieldPtr p2 0))] .bool = .ok (.bool b) m := by
  let ⟨o, hO⟩ := cmpVal_vecLike h1.value h2.value
  let ⟨hC, hE⟩ := compare_refs (.inl h1.vecTy) h1.first_ok.2 h2.first_ok.2 hO
  exact ⟨⟨o, hC⟩, hE⟩

/-- `Ord::cmp` of second fields of type `usize`. -/
theorem TwoFieldsV2.compare_usize {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {t : MirTy} {fl : LayoutData} {p1 p2 : PtrVal}
    {aid1 aid2 : AllocId} {a1 a2 : Allocation} {v1 v2 x1 x2 : Val}
    {ids1 ids2 : List AllocId}
    (h1 : TwoFieldsV2 m w s l t (.int .isize false) fl p1 aid1 a1 v1 x1 ids1)
    (h2 : TwoFieldsV2 m w s l t (.int .isize false) fl p2 aid2 a2 v2 x2
      ids2) :
    ∃ o, execCoreCallOpWithMemOutcome m (.refIntOrdCmp .isize false)
      [(.ref .shared (.int .isize false), .ptr (fieldPtr p1 24)),
        (.ref .shared (.int .isize false), .ptr (fieldPtr p2 24))]
      .ordering = .ok (.ordering o) m :=
  compare_ints (q1 := fieldPtr p1 24) (q2 := fieldPtr p2 24) h1.whole.id
    h2.whole.id h1.second_ok.2.2.1 h2.second_ok.2.2.1 h1.second_ok.2.2.2
    h2.second_ok.2.2.2

/-- `Ord::cmp` of second fields of type `bool`. -/
theorem TwoFieldsV2.compare_bool {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {t : MirTy} {fl : LayoutData} {p1 p2 : PtrVal}
    {aid1 aid2 : AllocId} {a1 a2 : Allocation} {v1 v2 x1 x2 : Val}
    {ids1 ids2 : List AllocId}
    (h1 : TwoFieldsV2 m w s l t .bool fl p1 aid1 a1 v1 x1 ids1)
    (h2 : TwoFieldsV2 m w s l t .bool fl p2 aid2 a2 v2 x2 ids2) :
    ∃ o, execCoreCallOpWithMemOutcome m (.structural (.cmp .bool))
      [(.ref .shared .bool, .ptr (fieldPtr p1 24)),
        (.ref .shared .bool, .ptr (fieldPtr p2 24))] .ordering =
          .ok (.ordering o) m := by
  have hRd : ∀ {p : PtrVal} {aid : AllocId} {a : Allocation} {v x : Val}
      {ids : List AllocId}, TwoFieldsV2 m w s l t .bool fl p aid a v x ids →
      readOwnedRefV2 m .bool (fieldPtr p 24) = .ok x := by
    intro p aid a v x ids h
    unfold readOwnedRefV2
    rw [iteF (isUnsizedTy .bool || !isOwnedDataTyV2 .bool) rfl,
      h.second_ok.1, show (fieldPtr p 24).allocId = some aid from h.whole.id]
    dsimp only
    rw [h.second_ok.2.2.1]
  let ⟨o, hO⟩ := cmp_bool m h1.second_ok.2.2.2 h2.second_ok.2.2.2
  exact ⟨o, (compare_refs (w := w) (s := s) (.inr rfl) (hRd h1) (hRd h2)
    hO).1⟩

/-! ## A struct of one integer -/

/-- What a valid reference `p` to a struct whose only field is an integer says
about its value `x`. -/
structure OneIntV2 (m : MemoryState) (isMut : Bool) (w : IntWidth) (s : Bool)
    (l : StructLayout) (p : PtrVal) (aid : AllocId) (a : Allocation)
    (x : Val) : Prop where
  whole : StructAtV2 m isMut l [.int w s] (intLayout w) p aid a [x]
  field : decodeValV2 profileV2TargetEndian (.int w s)
    ((((a.bytes.drop p.offsetBytes.toNat).take (intLayout w).size).drop
      0).take (intLayout w).size) = .ok (some x)
  len : a.bytes.length < Nat.pow 2 64

theorem entry_oneInt {body : Body} {q : Query} {r : Mutability}
    {w : IntWidth} {s : Bool} {l : StructLayout} {p : PtrVal}
    (hV : ValidEntryArgsV2 body q)
    (hOffs : l.fieldOffsets = [0])
    (hLay : layoutOfTyV2 (.struct_ l [.int w s]) = some (intLayout w))
    (h : refValidInMem (entryMemoryWithCaller q.callerMem) r
      (.struct_ l [.int w s]) (.ptr p) = .ok ()) :
    ∃ aid a x, OneIntV2 (entryMemoryWithCaller q.callerMem)
      (Mutability.beq r .mut) w s l p aid a x := by
  let ⟨aid, a, vs, hAt⟩ := structAt_of_refValid h hLay
    (by cases w <;> rfl) rfl
  have hF := hAt.fields
  rw [hOffs] at hF
  let ⟨fl, x, vs1, hVs, hL, hD, hF1⟩ := fields_cons hF
  cases fields_nil hF1
  subst hVs
  cases (layout_int w s).symm.trans hL
  exact ⟨aid, a, x, hAt, hD, entryMemoryWithCaller_bytes_lt q.callerMem hV.1
    hAt.acc.find⟩

theorem OneIntV2.framed {m m' : MemoryState} {isMut : Bool} {w : IntWidth}
    {s : Bool} {l : StructLayout} {p : PtrVal} {aid : AllocId} {a : Allocation}
    {x : Val} {W : AllocId → Prop} (h : OneIntV2 m isMut w s l p aid a x)
    (hFr : FramedV2 W m m') (hN : ¬ W aid) :
    OneIntV2 m' isMut w s l p aid a x :=
  ⟨⟨h.whole.id, h.whole.acc.frame (sameAt_of_framed hFr h.whole.acc.find hN),
    h.whole.fields, ⟨[aid], rfl⟩⟩, h.field, h.len⟩

/-- Reading the field in place. -/
theorem OneIntV2.load {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {s : Bool} {l : StructLayout} {p : PtrVal} {aid : AllocId} {a : Allocation}
    {x : Val} (h : OneIntV2 m isMut w s l p aid a x) :
    loadIndirectV2 m (.int w s) ⟨aid, p.offsetBytes.toNat + 0⟩ =
        .ok (some x) ∧
      checkValV2 x (.int w s) = true := by
  have hOff : 0 + (intLayout w).size ≤ (intLayout w).size :=
    Nat.le_of_eq (Nat.zero_add _)
  refine ⟨load_field h.whole h.field (layout_int w s) hOff
    (ble_of_le (Nat.le_refl _)) (by cases w <;> rfl) h.len, ?_⟩
  refine decodeInt_check ?_ h.field
  rw [field_bytes hOff, Nat.add_zero,
    list_drop_take_len _ _ _ h.whole.acc.bounds, intSize]

/-- Writing the field through a mutable reference. -/
theorem OneIntV2.store {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {p : PtrVal} {aid : AllocId} {a : Allocation}
    {x v : Val} (h : OneIntV2 m true w s l p aid a x)
    (hC : checkValV2 v (.int w s) = true) :
    ∃ m', ∀ locals : List LocalSlot, writePlaceDestV2 locals m
      (.derefProjected (.struct_ l [.int w s]) (intLayout w) (.int w s) 0 p)
      (.int w s) v = .ok (locals, m') := by
  let ⟨E, hE, hLen, _⟩ := encode_int hC
  let ⟨m', hW⟩ := h.whole.acc.write (hLen.trans (intSize w).symm)
  refine ⟨m', fun locals => ?_⟩
  unfold writePlaceDestV2
  rw [hC, iteF (!true) rfl]
  dsimp only
  rw [h.whole.id]
  dsimp only
  rw [h.whole.acc.find]
  dsimp only
  refine stepF ?_ ?_
  · rw [h.whole.acc.live, h.whole.acc.aligned]
    unfold isInBounds
    rw [ble_of_le h.whole.acc.bounds]
    rfl
  · unfold storeIndirectV2
    rw [layout_int]
    dsimp only
    rw [hE]
    dsimp only
    rw [show writeBytes m ⟨aid, p.offsetBytes.toNat + 0⟩ (intLayout w).alignLog2
      E = .ok m' from hW]

/-- The field through its own reference and in place. -/
theorem OneIntV2.field_ok {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {p : PtrVal} {aid : AllocId} {a : Allocation} {x : Val}
    (h : OneIntV2 m false w s l p aid a x) :
    refValidInMem m .shared (.int w s) (.ptr (fieldPtr p 0)) = .ok () ∧
      loadIndirectV2 m (.int w s) ⟨aid, p.offsetBytes.toNat + 0⟩ =
        .ok (some x) ∧
      loadIndirectV2 m (.int w s) ⟨aid, (fieldPtr p 0).offsetBytes.toNat⟩ =
        .ok (some x) ∧
      checkValV2 x (.int w s) = true := by
  have hOff : 0 + (intLayout w).size ≤ (intLayout w).size :=
    Nat.le_of_eq (Nat.zero_add _)
  have hLe : Nat.ble (intLayout w).alignLog2 (intLayout w).alignLog2 = true :=
    ble_of_le (Nat.le_refl _)
  have hMod : Nat.beq (Nat.mod 0 (Nat.pow 2 (intLayout w).alignLog2)) 0 =
      true := by cases w <;> rfl
  let ⟨hEq, hAcc⟩ := AccV2.field (off := 0) (fl := intLayout w) h.whole.acc
    hOff hLe hMod h.len
  have hLoad := load_field h.whole h.field (layout_int w s) hOff hLe hMod h.len
  have hDec : decodeValV2 profileV2TargetEndian (.int w s)
      ((a.bytes.drop (fieldPtr p 0).offsetBytes.toNat).take
        (intLayout w).size) = .ok (some x) := by
    have hD := h.field
    rw [field_bytes hOff] at hD
    rw [hEq]
    exact hD
  have hLen := list_drop_take_len _ _ _ hAcc.bounds
  rw [intSize] at hLen
  refine ⟨?_, hLoad, by rw [hEq]; exact hLoad, decodeInt_check (by
    rw [intSize]; exact hLen) hDec⟩
  rw [refValidInMem_ptr_eq m .shared (.int w s) _ rfl rfl]
  unfold refPtrBody
  refine stepF rfl ?_
  rw [layout_int, show (fieldPtr p 0).allocId = some aid from h.whole.id]
  dsimp only
  rw [hAcc.find]
  dsimp only
  refine stepF rfl (stepF rfl (stepF ?_ (stepF rfl (stepF rfl ?_))))
  · rw [hAcc.live, hAcc.aligned]
    unfold isInBounds
    rw [ble_of_le hAcc.bounds]
    rfl
  · rw [hDec]
    rfl

/-- `copy *_k` of a valid reference to such a struct. -/
theorem OneIntV2.copy {bl : List MirTy} {locals : List LocalSlot}
    {m : MemoryState} {vt : List VTableDesc} {k : LocalId} {w : IntWidth}
    {s : Bool} {l : StructLayout} {p : PtrVal} {aid : AllocId}
    {a : Allocation} {x : Val} {r : Mutability} {isMut : Bool}
    (h : OneIntV2 m isMut w s l p aid a x)
    (hTy : Trusted.MirSemantics.getElem? bl k =
      some (.ref r (.struct_ l [.int w s])))
    (hSlot : Trusted.MirSemantics.getElem? locals k =
      some (.immediate (some (.ptr p))))
    (hLay : layoutOfTyV2 (.struct_ l [.int w s]) = some (intLayout w)) :
    evalRvalueV2 bl locals m (.struct_ l [.int w s])
      (.use (.copy ⟨k, [.deref]⟩)) vt = .ok (.tuple [x], locals, m) := by
  have hLoad : loadIndirectV2 m (.struct_ l [.int w s])
      ⟨aid, p.offsetBytes.toNat⟩ = .ok (some (.tuple [x])) := by
    unfold loadIndirectV2
    rw [hLay]
    dsimp only
    rw [h.whole.acc.read]
    dsimp only
    rw [decode_struct, hLay]
    dsimp only
    rw [list_drop_take_len _ _ _ h.whole.acc.bounds,
      Anneal.InitLemmas.nat_beq_refl, iteF (!true) rfl, h.whole.fields]
  have hRd : readPlaceV2 bl locals m false ⟨k, [.deref]⟩ =
      .ok (.struct_ l [.int w s], some (.tuple [x]), locals, m) := by
    unfold readPlaceV2
    dsimp only
    rw [hTy, hSlot]
    dsimp only
    rw [iteF false rfl, iteF (!List.isEmpty ([] : List ProjectionElem)) rfl,
      iteF (isUnsizedTy (.struct_ l [.int w s])) rfl, hLay]
    dsimp only
    rw [h.whole.id]
    dsimp only
    rw [hLoad]
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [hRd]
  dsimp only
  rw [tyBeq]
  rfl

/-- `Ord::cmp` of the fields of two such structs. -/
theorem OneIntV2.compare {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {p1 p2 : PtrVal} {aid1 aid2 : AllocId}
    {a1 a2 : Allocation} {x1 x2 : Val}
    (h1 : OneIntV2 m false w s l p1 aid1 a1 x1)
    (h2 : OneIntV2 m false w s l p2 aid2 a2 x2) :
    ∃ o, execCoreCallOpWithMemOutcome m (.refIntOrdCmp w s)
      [(.ref .shared (.int w s), .ptr (fieldPtr p1 0)),
        (.ref .shared (.int w s), .ptr (fieldPtr p2 0))] .ordering =
          .ok (.ordering o) m :=
  compare_ints (q1 := fieldPtr p1 0) (q2 := fieldPtr p2 0) h1.whole.id
    h2.whole.id h1.field_ok.2.2.1 h2.field_ok.2.2.1 h1.field_ok.2.2.2
    h2.field_ok.2.2.2

/-- The struct that `copy *_k` reads does not overlap a local that is not in
memory. -/
theorem OneIntV2.copy_separate {bl : List MirTy} {locals : List LocalSlot}
    {m : MemoryState} {d k : LocalId} {w : IntWidth} {s : Bool}
    {l : StructLayout} {p : PtrVal} {aid : AllocId} {a : Allocation} {x : Val}
    {r : Mutability} {isMut : Bool} {old : Option Val}
    (h : OneIntV2 m isMut w s l p aid a x)
    (hDst : Trusted.MirSemantics.getElem? locals d = some (.immediate old))
    (hTy : Trusted.MirSemantics.getElem? bl k =
      some (.ref r (.struct_ l [.int w s])))
    (hSlot : Trusted.MirSemantics.getElem? locals k =
      some (.immediate (some (.ptr p))))
    (hLay : layoutOfTyV2 (.struct_ l [.int w s]) = some (intLayout w)) :
    checkAssignCopyHazardV2 bl locals m (.local d) (.struct_ l [.int w s])
      (.use (.copy ⟨k, [.deref]⟩)) = .ok () := by
  have hS : srcPlaceCopySpanV2 bl locals m ⟨k, [.deref]⟩ =
      some (.memRange aid p.offsetBytes.toNat (intLayout w).size) := by
    unfold srcPlaceCopySpanV2
    dsimp only
    rw [hTy, hSlot]
    dsimp only
    rw [h.whole.id]
    dsimp only
    rw [hLay]
    rfl
  have hD : destCopySpanV2 locals (.local d) (.struct_ l [.int w s]) =
      some (.immPath d []) := by
    unfold destCopySpanV2
    dsimp only
    rw [hDst]
  unfold checkAssignCopyHazardV2
  dsimp only
  rw [hS, hD]
  cases isMemoryCopyReprTyV2 (.struct_ l [.int w s]) <;> rfl

end Anneal.StructOpsV2

end
