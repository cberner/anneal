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
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Buffer
public import Anneal.AutoV2.Owned

public section

/-!
# Valid references to sized pointees (`Anneal.AutoV2.Pointee`)

`PointsTo m W mu ty aid off` is the invariant that the checker keeps for every
`&T` and `&mut T`. It implies `refValidInMem` (`PointsTo.refValid`), follows
from it at entry (`pointsTo_of_refValid`), survives evolution of memory
(`PointsTo.ext`), and passes to a borrowed field (`PointsTo.sub`).
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The leaf fits in a pointee with layout `lay`. -/
@[expose] noncomputable def leafFits (lay : LayoutData) (p : Nat × Leaf) :
    Bool :=
  Nat.ble (p.1 + p.2.size) lay.size && Nat.ble p.2.al lay.alignLog2 &&
    alignedTo p.1 p.2.al

/-- Integers, `bool`, `char`, arrays, `Vec`s, and structs. -/
@[expose] def isPointeeShape : MirTy → Bool
  | .int _ _ | .bool | .char | .array _ _ | .vec _ | .struct_ _ _ => true
  | _ => false

/-- Whether a place of type `ty` holds references. The semantics follows them
(`isRefHolderTyV2`, `lendsMore`), and the checker does not. -/
@[expose] noncomputable def holdsRefs (ty : MirTy) : Bool :=
  isRefHolderTyV2 ty || tyHasRefLeafV2 ty || lendsMore ty

/-- No leaf owns an opaque boxed error (`NoErrors`), so a value stays valid in
another memory (`walk_follows`). -/
@[expose] noncomputable def leavesPlain : List (Nat × Leaf) → Bool
  | [] => true
  | (_, .other ty _ _) :: ls => (opaqueErrorStorageOkV2 true ty &&
      !tyContainsUnsafeCellOrAtomic ty) && leavesPlain ls
  | (_, .ints _ _) :: ls | (_, .vec _ _) :: ls => leavesPlain ls

theorem leavesPlain_mem {d n al : Nat} {ty : MirTy} :
    ∀ {ls : List (Nat × Leaf)}, leavesPlain ls = true →
      (d, Leaf.other ty n al) ∈ ls → NoErrors ty
  | [], _, hm => by cases hm
  | (_, .other _ _ _) :: ls, h, hm => by
    cases hm with
    | head =>
      have h := bool_and_left h
      exact ⟨bool_and_left h, bool_not_true_eq_false (bool_and_right h)⟩
    | tail _ hm => exact leavesPlain_mem (ls := ls) (bool_and_right h) hm
  | (_, .ints _ _) :: ls, h, hm | (_, .vec _ _) :: ls, h, hm => by
    cases hm with
    | tail _ hm => exact leavesPlain_mem (ls := ls) h hm

/-- Layout and leaves of a pointee type that the checker supports. -/
@[expose] noncomputable def pointeeLeaves (ty : MirTy) :
    Option (LayoutData × List (Nat × Leaf)) :=
  match layoutOfTyV2 ty, leavesOf 0 ty with
  | some lay, some ls =>
    if isPointeeShape ty && !holdsRefs ty && leavesPlain ls &&
        (Nat.blt 0 lay.size && ls.all (leafFits lay) &&
        (isSupportedV2PointeeTy ty || isOwnedDataTyV2 ty) &&
        !tyContainsUnsafeCellOrAtomic ty) then
      some (lay, ls)
    else none
  | _, _ => none

theorem pointeeLeaves_inv {ty : MirTy} {lay : LayoutData}
    {ls : List (Nat × Leaf)} (h : pointeeLeaves ty = some (lay, ls)) :
    layoutOfTyV2 ty = some lay ∧ leavesOf 0 ty = some ls ∧ 0 < lay.size ∧
      (∀ p, p ∈ ls → leafFits lay p = true) ∧
      (isSupportedV2PointeeTy ty || isOwnedDataTyV2 ty) = true ∧
      tyContainsUnsafeCellOrAtomic ty = false := by
  unfold pointeeLeaves at h
  induction h1 : layoutOfTyV2 ty with
  | none => rw [h1] at h; injection h
  | some lay' =>
    rw [h1] at h
    induction h2 : leavesOf 0 ty with
    | none => rw [h2] at h; injection h
    | some ls' =>
      rw [h2] at h
      dsimp only at h
      induction hc : (isPointeeShape ty && !holdsRefs ty && leavesPlain ls' &&
          (Nat.blt 0 lay'.size && ls'.all (leafFits lay') &&
          (isSupportedV2PointeeTy ty || isOwnedDataTyV2 ty) &&
          !tyContainsUnsafeCellOrAtomic ty)) with
      | false => rw [hc] at h; injection h
      | true =>
        rw [hc] at h
        injection h with h
        injection h with ha hb
        subst ha
        subst hb
        have hc := bool_and_right hc
        have h3 := bool_and_left hc
        have h4 := bool_and_left h3
        exact ⟨rfl, rfl, (nat_blt_iff _ _).mp (bool_and_left h4),
          all_mem (bool_and_right h4), bool_and_right h3,
          bool_not_true_eq_false (bool_and_right hc)⟩

theorem pointeeLeaves_shape {ty : MirTy} {q : LayoutData × List (Nat × Leaf)}
    (h : pointeeLeaves ty = some q) : isPointeeShape ty = true := by
  unfold pointeeLeaves at h
  induction h1 : layoutOfTyV2 ty with
  | none => rw [h1] at h; injection h
  | some lay =>
    rw [h1] at h
    induction h2 : leavesOf 0 ty with
    | none => rw [h2] at h; injection h
    | some ls =>
      rw [h2] at h
      dsimp only at h
      induction h3 : isPointeeShape ty with
      | true => rfl
      | false => rw [h3] at h; injection h

theorem pointeeLeaves_plain {ty : MirTy} {lay : LayoutData}
    {ls : List (Nat × Leaf)} (h : pointeeLeaves ty = some (lay, ls)) :
    leavesPlain ls = true := by
  unfold pointeeLeaves at h
  induction h1 : layoutOfTyV2 ty with
  | none => rw [h1] at h; injection h
  | some lay' =>
    rw [h1] at h
    induction h2 : leavesOf 0 ty with
    | none => rw [h2] at h; injection h
    | some ls' =>
      rw [h2] at h
      dsimp only at h
      induction hc : (isPointeeShape ty && !holdsRefs ty && leavesPlain ls' &&
          (Nat.blt 0 lay'.size && ls'.all (leafFits lay') &&
          (isSupportedV2PointeeTy ty || isOwnedDataTyV2 ty) &&
          !tyContainsUnsafeCellOrAtomic ty)) with
      | false => rw [hc] at h; injection h
      | true =>
        rw [hc] at h
        injection h with h
        injection h with _ hb
        exact hb ▸ bool_and_right (bool_and_left hc)

/-- A pointee that the checker supports holds no references. -/
theorem pointeeLeaves_noRefs {ty : MirTy} {q : LayoutData × List (Nat × Leaf)}
    (h : pointeeLeaves ty = some q) :
    isRefHolderTyV2 ty = false ∧ tyHasRefLeafV2 ty = false ∧
      lendsMore ty = false := by
  have hShape := pointeeLeaves_shape h
  have hNo : holdsRefs ty = false := by
    unfold pointeeLeaves at h
    induction h1 : layoutOfTyV2 ty with
    | none => rw [h1] at h; injection h
    | some lay =>
      rw [h1] at h
      induction h2 : leavesOf 0 ty with
      | none => rw [h2] at h; injection h
      | some ls =>
        rw [h2] at h
        dsimp only at h
        rw [hShape] at h
        induction h3 : holdsRefs ty with
        | false => rfl
        | true => rw [h3] at h; injection h
  have hNo := bool_or_eq_false hNo
  have hRef := bool_or_eq_false hNo.1
  exact ⟨hRef.1, hRef.2, hNo.2⟩

/-- `bs` is a valid value of type `ty`, and the frame never writes a buffer that
it owns. -/
@[expose] def Frozen (m : MemoryState) (W : WriteSet) (mu : Bool) (ty : MirTy)
    (bs : List AllocByte) : Prop :=
  ∃ v r, decodeValV2 profileV2TargetEndian ty bs = .ok (some v) ∧
    ownWalk m mu ty v [] = .ok r ∧ ∀ b, b ∈ r → ∀ i, ¬ W b i

/-- How a frame may access the leaf at displacement `p.1` of the pointee at
`off` in allocation `aid`: a `Vec` handle is never overwritten, and through a
`&mut` every integer below it may be. Of a type that the checker does not take
apart, nothing is overwritten. -/
@[expose] def LeafAccess (m : MemoryState) (W : WriteSet) (mu : Bool)
    (bs : List AllocByte) (aid : AllocId) (off : Nat) (p : Nat × Leaf) :
    Prop :=
  match p with
  | (d, .ints n _) => mu = true → ∀ i, i < n → W aid (off + d + i)
  | (d, .vec w _) =>
    (∀ i, i < 24 → ¬ W aid (off + d + i)) ∧
    (mu = true → ∀ bp cap len b,
      decodeVecHandleV2 .little ((bs.drop d).take 24) =
        some (.vec bp cap len) →
      bp.allocId = some b →
      ∀ i, i < len.toNat * (intLayout w).size →
        W b (bp.offsetBytes.toNat + i))
  | (d, .other ty n _) =>
    (∀ i, i < n → ¬ W aid (off + d + i)) ∧
    Frozen m W mu ty ((bs.drop d).take n)

/-- `off` in allocation `aid` holds a valid `ty`. -/
@[expose] def PointsTo (m : MemoryState) (W : WriteSet) (mu : Bool)
    (ty : MirTy) (aid : AllocId) (off : Nat) : Prop :=
  ∃ a lay ls vis,
    pointeeLeaves ty = some (lay, ls) ∧ look m aid = some a ∧
    a.live = true ∧ (mu = true → a.mutability = .mut) ∧
    isAligned a off lay.alignLog2 = true ∧
    off + lay.size ≤ a.bytes.length ∧
    (∀ p, p ∈ ls → LeafBytes (a.bytes.drop off) p) ∧
    bufWalk m mu (a.bytes.drop off) [aid] ls = .ok vis ∧
    (∀ p, p ∈ ls → LeafAccess m W mu (a.bytes.drop off) aid off p)

/-! ## `refValidInMem` for supported pointees -/

/-- `refValidInMem` for a sized pointee behind a thin pointer into an
allocation. -/
@[expose] noncomputable def thinValid (m : MemoryState) (mu : Mutability)
    (ty : MirTy) (lay : LayoutData) (aid : AllocId) (off : Nat) :
    Except FaultKind Unit :=
  match look m aid with
  | none => .error (spanFaultV2 none off lay.size)
  | some a =>
    if !a.live || !isInBounds a off lay.size ||
        !isAligned a off lay.alignLog2 then
      .error (spanFaultV2 (some a) off lay.size)
    else if Mutability.beq mu .mut && Nat.blt 0 lay.size &&
        !Mutability.beq a.mutability .mut then
      .error .undefined
    else
      match decodeValV2 profileV2TargetEndian ty
          ((a.bytes.drop off).take lay.size) with
      | .ok (some v) =>
        recOwnedValidFromV2 m (Mutability.beq mu .mut) [aid] ty v
      | .ok none => .error .undefined
      | .error k => .error k

theorem pointee_supported {ty : MirTy}
    (h : (isSupportedV2PointeeTy ty || isOwnedDataTyV2 ty) = true) :
    unsupportedSizedRefV2 ty = false := by
  unfold unsupportedSizedRefV2
  induction h1 : isSupportedV2PointeeTy ty with
  | true => rfl
  | false =>
    rw [h1] at h
    rw [show isOwnedDataTyV2 ty = true from h, Bool.or_true]
    rfl

theorem refValid_eq_thinValid {ty : MirTy} {lay : LayoutData}
    {ls : List (Nat × Leaf)} (hp : pointeeLeaves ty = some (lay, ls))
    (m : MemoryState) (mu : Mutability) (aid : AllocId) (o : UInt64)
    (w : IntWidth) :
    refValidInMem m mu ty (.ptr ⟨some aid, o, w⟩) =
      thinValid m mu ty lay aid o.toNat := by
  have hShape := pointeeLeaves_shape hp
  exact match pointeeLeaves_inv hp with
  | ⟨hLay, hLs, _, _, hSup, hCell⟩ => by
    have hSup' := pointee_supported hSup
    have hThin : isThinShape ty = true := by
      cases ty <;> first | rfl | injection hShape
    rw [refValid_ptr hThin m mu aid o w, hSup', hLay]
    dsimp only
    rw [hCell]
    unfold thinValid look
    cases findAllocation aid m.allocations with
    | none => rfl
    | some a =>
      dsimp only
      cases decodeValV2 profileV2TargetEndian ty
          ((a.bytes.drop o.toNat).take lay.size) with
      | error k => rfl
      | ok v =>
        cases v with
        | none => rfl
        | some v =>
          dsimp only
          rw [pointeeValid_plain (pointeeLeaves_noRefs hp).2.2]
          rfl

theorem recOwnedValidFrom_eq (m : MemoryState) (mu : Bool)
    (vis : List AllocId) (ty : MirTy) (v : Val) :
    recOwnedValidFromV2 m mu vis ty v =
      match ownWalk m mu ty v vis with
      | .ok _ => .ok ()
      | .error k => .error k := rfl

/-- `PointsTo` implies the reference check of the semantics. -/
theorem PointsTo.refValid {m : MemoryState} {W : WriteSet} {rm : Mutability}
    {ty : MirTy} {aid : AllocId} {o : UInt64} (w : IntWidth)
    (h : PointsTo m W (Mutability.beq rm .mut) ty aid o.toNat) :
    refValidInMem m rm ty (.ptr ⟨some aid, o, w⟩) = .ok () := by
  exact match h with
  | ⟨a, lay, ls, vis, hp, ha, hl, hm, hal, hb, hLeaf, hWalk, _⟩ => by
    exact match pointeeLeaves_inv hp with
    | ⟨hLay, hLs, _, _, _, _⟩ => by
      have hIn : 0 + lay.size ≤ (a.bytes.drop o.toNat).length := by
        rw [Nat.zero_add, length_drop]
        exact le_sub_of_add_le hb
      exact match leaves_decode (a.bytes.drop o.toNat) ty 0 ls lay hLs hLay hIn
          hLeaf with
      | ⟨v, hv, _⟩ => by
        have hw := (decode_leaves m (Mutability.beq rm .mut)
          (a.bytes.drop o.toNat) ty 0 ls lay v hLs hLay hIn hv).2 [aid]
        have hv' : decodeValV2 profileV2TargetEndian ty
            ((a.bytes.drop o.toNat).take lay.size) = .ok (some v) := hv
        rw [refValid_eq_thinValid hp]
        unfold thinValid
        rw [ha]
        dsimp only
        have hG : (Mutability.beq rm .mut && Nat.blt 0 lay.size &&
            !Mutability.beq a.mutability .mut) = false := by
          induction hmu : Mutability.beq rm .mut with
          | false => rfl
          | true =>
            rw [hm hmu]
            induction Nat.blt 0 lay.size <;> rfl
        have hIB : isInBounds a o.toNat lay.size = true := nat_ble_true hb
        rw [hl, hIB, hal, hG, hv']
        dsimp only
        rw [recOwnedValidFrom_eq, hw, hWalk]
        rfl

theorem and_true_and (x y : Bool) : (x && true && y) = (x && y) := by
  induction x <;> rfl

/-- The reference check of the semantics, together with an access bound, gives
`PointsTo`. -/
theorem pointsTo_of_refValid {m : MemoryState} {W : WriteSet}
    {rm : Mutability} {ty : MirTy} {p : PtrVal} {lay : LayoutData}
    {ls : List (Nat × Leaf)} (hp : pointeeLeaves ty = some (lay, ls))
    (h : refValidInMem m rm ty (.ptr p) = .ok ())
    (hAcc : ∀ aid a vis, p.allocId = some aid → look m aid = some a →
      bufWalk m (Mutability.beq rm .mut) (a.bytes.drop p.offsetBytes.toNat)
        [aid] ls = .ok vis →
      ∀ q, q ∈ ls → LeafAccess m W (Mutability.beq rm .mut)
        (a.bytes.drop p.offsetBytes.toNat) aid p.offsetBytes.toNat q) :
    ∃ aid, p.allocId = some aid ∧
      PointsTo m W (Mutability.beq rm .mut) ty aid p.offsetBytes.toNat := by
  have hShape := pointeeLeaves_shape hp
  exact match pointeeLeaves_inv hp with
  | ⟨hLay, hLs, hPos, _, hSup, hCell⟩ => by
    induction p with
    | mk pa o w =>
      induction pa with
      | none =>
        have hBody : refValidInMem m rm ty (.ptr ⟨none, o, w⟩) =
            (match layoutOfTyV2 ty with
            | none => .error .unsupported
            | some lay =>
              if Nat.beq o.toNat 0 || Nat.blt 0 lay.size then
                .error .undefined
              else if !Nat.beq (Nat.mod o.toNat (Nat.pow 2 lay.alignLog2)) 0
              then .error .undefined
              else if tyContainsUnsafeCellOrAtomic ty then
                refPointeeBytesValidV2 m (Mutability.beq rm .mut) [] ty []
              else match decodeValV2 profileV2TargetEndian ty [] with
                | .ok (some v) =>
                  ownedValidInMem m (Mutability.beq rm .mut) ty v
                | .ok none => .error .undefined
                | .error k => .error k) := by
          have hSup' := pointee_supported hSup
          cases ty with
          | int w s => rfl
          | bool => rfl
          | char => rfl
          | array e n | vec e | struct_ l fs =>
            change (if _ = true then _ else _) = _
            rw [hSup']
            rfl
          | _ => injection hShape
        rw [hBody, hLay] at h
        dsimp only at h
        rw [nat_blt_true hPos] at h
        revert h
        induction Nat.beq o.toNat 0 <;> intro h <;> injection h
      | some aid =>
        refine ⟨aid, rfl, ?_⟩
        rw [refValid_eq_thinValid hp] at h
        unfold thinValid at h
        induction ha : look m aid with
        | none => rw [ha] at h; injection h
        | some a =>
          rw [ha] at h
          dsimp only at h
          induction h1 : a.live with
          | false => rw [h1] at h; injection h
          | true =>
            rw [h1] at h
            induction h2 : isInBounds a o.toNat lay.size with
            | false => rw [h2] at h; injection h
            | true =>
              rw [h2] at h
              induction h3 : isAligned a o.toNat lay.alignLog2 with
              | false => rw [h3] at h; injection h
              | true =>
                rw [h3, nat_blt_true hPos, and_true_and] at h
                induction h4 : (Mutability.beq rm .mut &&
                    !Mutability.beq a.mutability .mut) with
                | true => rw [h4] at h; injection h
                | false =>
                  rw [h4] at h
                  have hb : o.toNat + lay.size ≤ a.bytes.length :=
                    (nat_ble_iff _ _).mp h2
                  have hIn : 0 + lay.size ≤ (a.bytes.drop o.toNat).length := by
                    rw [Nat.zero_add, length_drop]
                    exact le_sub_of_add_le hb
                  induction h5 : decodeValV2 profileV2TargetEndian ty
                      ((a.bytes.drop o.toNat).take lay.size) with
                  | error k => rw [h5] at h; injection h
                  | ok ov =>
                    rw [h5] at h
                    induction ov with
                    | none => injection h
                    | some v =>
                      have hDec := decode_leaves m (Mutability.beq rm .mut)
                        (a.bytes.drop o.toNat) ty 0 ls lay v hLs hLay hIn h5
                      dsimp only at h
                      rw [recOwnedValidFrom_eq, hDec.2] at h
                      induction h6 : bufWalk m (Mutability.beq rm .mut)
                          (a.bytes.drop o.toNat) [aid] ls with
                      | error k => rw [h6] at h; injection h
                      | ok vis =>
                        exact ⟨a, lay, ls, vis, hp, ha, h1, mut_of_guard h4,
                          h3, hb, hDec.1, h6, hAcc aid a vis rfl ha h6⟩

/-! ## Preservation while memory evolves -/

theorem take_congr {α : Type} :
    ∀ (n : Nat) {xs ys : List α},
      (∀ i, i < n → Trusted.MirSemantics.getElem? xs i =
        Trusted.MirSemantics.getElem? ys i) → xs.take n = ys.take n
  | 0, _, _, _ => rfl
  | n + 1, [], [], _ => rfl
  | n + 1, [], _ :: _, h => by
    have := h 0 (Nat.succ_pos n)
    injection this
  | n + 1, _ :: _, [], h => by
    have := h 0 (Nat.succ_pos n)
    injection this
  | n + 1, x :: xs, y :: ys, h => by
    have h0 := h 0 (Nat.succ_pos n)
    injection h0 with h0
    subst h0
    exact congrArg (x :: ·) (take_congr n (fun i hi =>
      h (i + 1) (Nat.succ_lt_succ hi)))

/-- A window without writable positions keeps its bytes. -/
theorem AllocEvolves.window {w : Nat → Prop} {a b : Allocation}
    (h : AllocEvolves w a b) (off d n : Nat)
    (hw : ∀ i, i < n → ¬ w (off + d + i)) :
    ((b.bytes.drop off).drop d).take n =
      ((a.bytes.drop off).drop d).take n := by
  refine take_congr n (fun i hi => ?_)
  rw [drop_drop, drop_drop, getElem?_drop, getElem?_drop]
  induction h.bytes (off + d + i) with
  | inl he => exact he
  | inr hc => exact absurd hc.1 (hw i hi)

theorem recEnterBuf_ext {W : WriteSet} {B m : MemoryState} {mu : Bool}
    {hr hr' : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    {vis r : List AllocId} {w : IntWidth} {s : Bool} {p : PtrVal}
    {cap len : UInt64} (hExt : MemExt W B m)
    (h : recEnterBufV2 B mu hr vis (.int w s) p cap len = .ok r) :
    recEnterBufV2 m mu hr' vis (.int w s) p cap len = .ok r := by
  rw [recEnterBuf_int_eq] at h
  rw [recEnterBuf_int_eq]
  induction he : enterVis vis p with
  | none => rw [he] at h; injection h
  | some vis' =>
    rw [he] at h
    dsimp only at h
    dsimp only
    induction ho : ownedHeapBufValidInMem B mu (.int w s) p cap len with
    | error k => rw [ho] at h; injection h
    | ok u =>
      rw [ho] at h
      rw [ownedBuf_of_bufOk s ((bufOk_of_ownedBuf ho).ext hExt)]
      exact h

/-- An allocation without writable positions does not change. -/
theorem MemExt.same {W : WriteSet} {B m : MemoryState} (h : MemExt W B m)
    {aid : AllocId} (hw : ∀ i, ¬ W aid i) : SameAt B m aid := by
  intro a ha
  exact match h.keep aid a ha with
  | ⟨b, hb, hab⟩ => by
    have hBytes : b.bytes = a.bytes := by
      have h1 : b.bytes.take a.bytes.length = a.bytes.take a.bytes.length :=
        take_congr _ (fun i _ => by
          induction hab.bytes i with
          | inl he => exact he
          | inr hc => exact absurd hc.1 (hw i))
      have h2 : b.bytes.take b.bytes.length = b.bytes :=
        take_length b.bytes
      rw [hab.len] at h2
      rw [← h2, h1]
      exact take_length a.bytes
    have hEq : b = a := by
      have h1 := hab.id
      have h2 := hab.align
      have h3 := hab.mutab
      have h4 := hab.live
      induction a
      induction b
      dsimp only at h1 h2 h3 h4 hBytes
      subst h1
      subst h2
      subst h3
      subst h4
      subst hBytes
      rfl
    rw [← hEq]
    exact hb

/-- The walk over a frozen value succeeds after memory evolved, for a shared
reference if it does for a `&mut`, and from any smaller list of visited
allocations. -/
theorem Frozen.walk {W : WriteSet} {B m : MemoryState} {mu mu' : Bool}
    {ty : MirTy} {bs : List AllocByte} {v : Val} {vis vis0 r : List AllocId}
    (hF : Frozen B W mu ty bs) (hExt : MemExt W B m)
    (hE : SameErrors B m none ty) (hmu : mu' = true → mu = true)
    (hv : decodeValV2 profileV2TargetEndian ty bs = .ok (some v))
    (h : ownWalk B mu ty v vis = .ok r) (hs : ∀ x, x ∈ vis0 → x ∈ vis) :
    ∃ r0, ownWalk m mu' ty v vis0 = .ok r0 ∧ SameRun vis r vis0 r0 := by
  exact match hF, ownWalk_same h (vis0 := []) (fun _ h => by cases h) with
  | ⟨v', r', hv', hw, hNo⟩, ⟨r1, h1, hR⟩ => by
    rw [hv] at hv'
    injection hv' with hv'
    injection hv' with hv'
    subst hv'
    rw [hw] at h1
    injection h1 with h1
    subst h1
    exact (ownWalk_follows (S := fun b => ∀ i, ¬ W b i)
      (fun aid hs => hExt.same hs) hmu hExt.size ty v hE).run h hs
      (fun x hx => by
        induction hR.all x hx with
        | inl h => exact .inl h
        | inr h => exact .inr (hNo x h))

theorem Frozen.ext {W : WriteSet} {B m : MemoryState} {mu mu' : Bool}
    {ty : MirTy} {bs : List AllocByte} (hF : Frozen B W mu ty bs)
    (hExt : MemExt W B m) (hE : SameErrors B m none ty)
    (hmu : mu' = true → mu = true) : Frozen m W mu' ty bs := by
  exact match hF with
  | ⟨v, r, hv, hw, hNo⟩ => by
    exact match hF.walk hExt hE hmu hv hw (fun _ h => h) with
    | ⟨r0, h1, hR⟩ => by
      exact ⟨v, r0, hv, h1, fun b hb => hNo b (hR.sub b hb)⟩

theorem enterVis_sub {vis vis0 r : List AllocId} {p : PtrVal}
    (h : enterVis vis p = some r) (hs : ∀ x, x ∈ vis0 → x ∈ vis) :
    (∀ x, x ∈ vis → x ∈ r) ∧
      ∃ r0, enterVis vis0 p = some r0 ∧ ∀ x, x ∈ r0 → x ∈ r := by
  unfold enterVis at h
  unfold enterVis
  induction hp : p.allocId with
  | none =>
    rw [hp] at h
    injection h with h
    subst h
    exact ⟨fun _ h => h, vis0, rfl, hs⟩
  | some aid =>
    rw [hp] at h
    dsimp only at h
    dsimp only
    induction hc : allocIdListContains aid vis with
    | true => rw [hc] at h; injection h
    | false =>
      rw [hc] at h
      injection h with h
      subst h
      have h0 : allocIdListContains aid vis0 = false :=
        contains_false_of_not_mem (fun hm =>
          not_mem_of_contains_false hc (hs _ hm))
      rw [h0]
      refine ⟨fun _ h => .tail _ h, aid :: vis0, rfl, fun x hx => ?_⟩
      cases hx with
      | head => exact .head _
      | tail _ hx => exact .tail _ (hs x hx)

theorem recEnterBuf_sub {m : MemoryState} {mu : Bool}
    {hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    {vis vis0 r : List AllocId} {w : IntWidth} {s : Bool} {p : PtrVal}
    {cap len : UInt64}
    (h : recEnterBufV2 m mu hr vis (.int w s) p cap len = .ok r)
    (hs : ∀ x, x ∈ vis0 → x ∈ vis) :
    (∀ x, x ∈ vis → x ∈ r) ∧
      ∃ r0, recEnterBufV2 m mu hr vis0 (.int w s) p cap len = .ok r0 ∧
        ∀ x, x ∈ r0 → x ∈ r := by
  rw [recEnterBuf_int_eq] at h
  induction he : enterVis vis p with
  | none => rw [he] at h; injection h
  | some r' =>
    rw [he] at h
    dsimp only at h
    induction ho : ownedHeapBufValidInMem m mu (.int w s) p cap len with
    | error k => rw [ho] at h; injection h
    | ok u =>
      rw [ho] at h
      injection h with h
      subst h
      exact match enterVis_sub he hs with
      | ⟨h1, r0, h2, h3⟩ => by
        refine ⟨h1, r0, ?_, h3⟩
        rw [recEnterBuf_int_eq, h2, ho]

/-- `bs'` agrees with `bs` on everything in leaf `p` that the walk looks at. -/
@[expose] def SameLeaf (B m : MemoryState) (W : WriteSet) (mu : Bool)
    (bs bs' : List AllocByte) (p : Nat × Leaf) : Prop :=
  match p with
  | (_, .ints _ _) => True
  | (d, .vec _ _) => (bs'.drop d).take 24 = (bs.drop d).take 24
  | (d, .other ty n _) => (bs'.drop d).take n = (bs.drop d).take n ∧
    Frozen B W mu ty ((bs.drop d).take n) ∧ SameErrors B m none ty

/-- The walk over the leaves succeeds after memory evolved, for a shared
reference if it does for a `&mut`, and from any smaller list of visited
allocations. -/
theorem bufWalk_run {W : WriteSet} {B m : MemoryState} {mu mu' : Bool}
    {bs bs' : List AllocByte} (hExt : MemExt W B m)
    (hmu : mu' = true → mu = true) :
    ∀ (ls : List (Nat × Leaf)) {vis vis0 r : List AllocId},
      (∀ p, p ∈ ls → SameLeaf B m W mu bs bs' p) →
      bufWalk B mu bs vis ls = .ok r → (∀ x, x ∈ vis0 → x ∈ vis) →
      (∀ x, x ∈ vis → x ∈ r) ∧
        ∃ r0, bufWalk m mu' bs' vis0 ls = .ok r0 ∧ ∀ x, x ∈ r0 → x ∈ r
  | [], vis, vis0, r, _, h, hs => by
    injection h with h
    subst h
    exact ⟨fun _ h => h, vis0, rfl, hs⟩
  | (_, .ints _ _) :: ls, vis, vis0, r, hL, h, hs =>
    bufWalk_run hExt hmu ls (vis := vis) (fun p hp => hL p (.tail _ hp)) h hs
  | (d, .vec w s) :: ls, vis, vis0, r, hL, h, hs => by
    have hWin : (bs'.drop d).take 24 = (bs.drop d).take 24 := hL _ (.head _)
    rw [bufWalk_vec] at h
    rw [bufWalk_vec, hWin]
    induction hd : decodeVecHandleV2 .little ((bs.drop d).take 24) with
    | none => rw [hd] at h; injection h
    | some v =>
      exact match decodeVecHandle_inv hd with
      | ⟨bp, cap, len, hv, _, _⟩ => by
        subst hv
        rw [hd] at h
        dsimp only at h
        dsimp only
        induction he : recEnterBufV2 B mu (fun _ _ _ => .error .unsupported) vis
            (.int w s) bp cap len with
        | error k => rw [he] at h; injection h
        | ok vis' =>
          rw [he] at h
          exact match recEnterBuf_sub he hs with
          | ⟨h1, r1, h2, h3⟩ => by
            have h4 := recEnterBuf_ext
              (hr' := fun _ _ _ => .error .unsupported) hExt h2
            have h5 : recEnterBufV2 m mu' (fun _ _ _ => .error .unsupported)
                vis0 (.int w s) bp cap len = .ok r1 := by
              induction mu' with
              | true => rw [hmu rfl] at h4; exact h4
              | false =>
                induction mu with
                | true => exact recEnterBuf_shared h4
                | false => exact h4
            exact match bufWalk_run hExt hmu ls
                (fun p hp => hL p (.tail _ hp)) h h3 with
            | ⟨h6, r2, h7, h8⟩ => by
              refine ⟨fun x hx => h6 x (h1 x hx), r2, ?_, h8⟩
              rw [h5]
              exact h7
  | (d, .other ty n al) :: ls, vis, vis0, r, hL, h, hs => by
    have hOne : (bs'.drop d).take n = (bs.drop d).take n ∧
        Frozen B W mu ty ((bs.drop d).take n) ∧ SameErrors B m none ty :=
      hL _ (.head _)
    rw [bufWalk_other] at h
    rw [bufWalk_other, hOne.1]
    induction hd : decodeValV2 profileV2TargetEndian ty ((bs.drop d).take n) with
    | error k => rw [hd] at h; injection h
    | ok o =>
      rw [hd] at h
      induction o with
      | none => injection h
      | some v =>
        dsimp only at h
        dsimp only
        induction hw : ownWalk B mu ty v vis with
        | error k => rw [hw] at h; injection h
        | ok vis' =>
          rw [hw] at h
          have hG := (ownWalk_follows (S := fun _ => True) (m := B) (m' := B)
            (mu := mu) (mu' := mu) (fun _ _ _ h => h) id (Nat.le_refl _) ty
            v (.inl rfl)).grows hw
          exact match hOne.2.1.walk hExt hOne.2.2 hmu hd hw hs with
          | ⟨r1, h1, hR⟩ => by
            exact match bufWalk_run hExt hmu ls
                (fun p hp => hL p (.tail _ hp)) h hR.sub with
            | ⟨h6, r2, h7, h8⟩ => by
              refine ⟨fun x hx => h6 x (hG x hx), r2, ?_, h8⟩
              rw [h1]
              exact h7

/-- The walk only adds allocations. -/
theorem bufWalk_grows {m : MemoryState} {mu : Bool} {bs : List AllocByte} :
    ∀ (ls : List (Nat × Leaf)) {vis r : List AllocId},
      bufWalk m mu bs vis ls = .ok r → ∀ x, x ∈ vis → x ∈ r
  | [], _, _, h, _, hx => by
    injection h with h
    subst h
    exact hx
  | (_, .ints _ _) :: ls, _, _, h, x, hx => bufWalk_grows ls h x hx
  | (d, .vec w s) :: ls, vis, r, h, x, hx => by
    rw [bufWalk_vec] at h
    induction hd : decodeVecHandleV2 .little ((bs.drop d).take 24) with
    | none => rw [hd] at h; injection h
    | some v =>
      exact match decodeVecHandle_inv hd with
      | ⟨bp, cap, len, hv, _, _⟩ => by
        subst hv
        rw [hd] at h
        dsimp only at h
        induction he : recEnterBufV2 m mu (fun _ _ _ => .error .unsupported) vis
            (.int w s) bp cap len with
        | error k => rw [he] at h; injection h
        | ok vis' =>
          rw [he] at h
          exact bufWalk_grows ls h x
            ((recEnterBuf_sub he (fun _ h => h)).1 x hx)
  | (d, .other ty n al) :: ls, vis, r, h, x, hx => by
    rw [bufWalk_other] at h
    induction hd : decodeValV2 profileV2TargetEndian ty ((bs.drop d).take n) with
    | error k => rw [hd] at h; injection h
    | ok o =>
      rw [hd] at h
      induction o with
      | none => injection h
      | some v =>
        dsimp only at h
        induction he : ownWalk m mu ty v vis with
        | error k => rw [he] at h; injection h
        | ok vis' =>
          rw [he] at h
          exact bufWalk_grows ls h x ((ownWalk_follows (S := fun _ => True)
            (m := m) (m' := m) (mu := mu) (mu' := mu) (fun _ _ _ h => h) id
            (Nat.le_refl _) ty v (.inl rfl)).grows he x hx)

/-- What the walk says about a value that the checker does not take apart: it
is valid, and the walk visits what it owns for the first time. -/
theorem bufWalk_value {m : MemoryState} {mu : Bool} {bs : List AllocByte}
    {vis0 : List AllocId} : ∀ {ls : List (Nat × Leaf)} {vis r : List AllocId}
      {d : Nat} {ty : MirTy} {n al : Nat}, bufWalk m mu bs vis ls = .ok r →
      (d, Leaf.other ty n al) ∈ ls → (∀ x, x ∈ vis0 → x ∈ vis) →
      ∃ v r0, decodeValV2 profileV2TargetEndian ty ((bs.drop d).take n) =
          .ok (some v) ∧ ownWalk m mu ty v vis0 = .ok r0 ∧
        ∀ b, b ∈ r0 → b ∈ vis0 ∨ (¬ b ∈ vis ∧ b ∈ r)
  | [], _, _, _, _, _, _, _, h, _ => by cases h
  | (_, .ints _ _) :: ls, vis, r, d, ty, n, al, hw, h, hs => by
    cases h with
    | tail _ h => exact bufWalk_value (ls := ls) hw h hs
  | (d', .vec w s) :: ls, vis, r, d, ty, n, al, hw, h, hs => by
    cases h with
    | tail _ h =>
      rw [bufWalk_vec] at hw
      induction hd : decodeVecHandleV2 .little ((bs.drop d').take 24) with
      | none => rw [hd] at hw; injection hw
      | some v =>
        exact match decodeVecHandle_inv hd with
        | ⟨bp, cap, len, hv, _, _⟩ => by
          subst hv
          rw [hd] at hw
          dsimp only at hw
          induction he : recEnterBufV2 m mu (fun _ _ _ => .error .unsupported) vis
              (.int w s) bp cap len with
          | error k => rw [he] at hw; injection hw
          | ok vis' =>
            rw [he] at hw
            have hG := (recEnterBuf_sub he (fun _ h => h)).1
            exact match bufWalk_value (ls := ls) hw h
                (fun x hx => hG x (hs x hx)) with
            | ⟨v, r0, h1, h2, h3⟩ => by
              exact ⟨v, r0, h1, h2, fun b hb => (h3 b hb).elim .inl
                fun h => .inr ⟨fun hm => h.1 (hG b hm), h.2⟩⟩
  | (d', .other ty' n' al') :: ls, vis, r, d, ty, n, al, hw, h, hs => by
    rw [bufWalk_other] at hw
    induction hd : decodeValV2 profileV2TargetEndian ty'
        ((bs.drop d').take n') with
    | error k => rw [hd] at hw; injection hw
    | ok o =>
      rw [hd] at hw
      induction o with
      | none => injection hw
      | some v =>
        dsimp only at hw
        induction he : ownWalk m mu ty' v vis with
        | error k => rw [he] at hw; injection hw
        | ok vis' =>
          rw [he] at hw
          have hG := (ownWalk_follows (S := fun _ => True) (m := m) (m' := m)
            (mu := mu) (mu' := mu) (fun _ _ _ h => h) id (Nat.le_refl _) ty'
            v (.inl rfl)).grows he
          cases h with
          | head =>
            exact match ownWalk_same he hs with
            | ⟨r0, h1, hR⟩ => by
              exact ⟨v, r0, hd, h1, fun b hb => (hR.new b hb).elim .inl
                fun h => .inr ⟨h, bufWalk_grows ls hw b (hR.sub b hb)⟩⟩
          | tail _ h =>
            exact match bufWalk_value (ls := ls) hw h
                (fun x hx => hG x (hs x hx)) with
            | ⟨v, r0, h1, h2, h3⟩ => by
              exact ⟨v, r0, h1, h2, fun b hb => (h3 b hb).elim .inl
                fun h => .inr ⟨fun hm => h.1 (hG b hm), h.2⟩⟩

/-- `bufWalk_value` for a walk that starts at the value. -/
theorem bufWalk_frozen {m : MemoryState} {mu : Bool} {bs : List AllocByte}
    {ls : List (Nat × Leaf)} {vis r : List AllocId} {d : Nat} {ty : MirTy}
    {n al : Nat} (hw : bufWalk m mu bs vis ls = .ok r)
    (h : (d, Leaf.other ty n al) ∈ ls) :
    ∃ v r0, decodeValV2 profileV2TargetEndian ty ((bs.drop d).take n) =
        .ok (some v) ∧ ownWalk m mu ty v [] = .ok r0 ∧
      ∀ b, b ∈ r0 → ¬ b ∈ vis ∧ b ∈ r :=
  match bufWalk_value (vis0 := []) hw h (fun _ h => nomatch h) with
  | ⟨v, r0, h1, h2, h3⟩ => ⟨v, r0, h1, h2, fun b hb =>
      (h3 b hb).elim (fun h => nomatch h) id⟩

/-- The walk only adds allocations, and it succeeds from any smaller set of
visited allocations. -/
theorem bufWalk_sub {m : MemoryState} {mu : Bool} {bs : List AllocByte}
    (ls : List (Nat × Leaf)) {vis vis0 r : List AllocId}
    (h : bufWalk m mu bs vis ls = .ok r) (hs : ∀ x, x ∈ vis0 → x ∈ vis) :
    (∀ x, x ∈ vis → x ∈ r) ∧
      ∃ r0, bufWalk m mu bs vis0 ls = .ok r0 ∧ ∀ x, x ∈ r0 → x ∈ r := by
  refine bufWalk_run (.refl (fun _ _ => False) m) id ls (fun p hp => ?_) h hs
  exact match p, hp with
  | (_, .ints _ _), _ => by exact True.intro
  | (_, .vec _ _), _ => by exact rfl
  | (d, .other ty n al), hp => by
    exact match bufWalk_frozen h hp with
    | ⟨v, r0, h1, h2, _⟩ => by
      exact ⟨rfl, ⟨v, r0, h1, h2, fun _ _ _ hf => hf⟩, .inl rfl⟩

theorem LeafBytes.ext {w : Nat → Prop} {a b : Allocation} {off : Nat}
    {p : Nat × Leaf} (h : AllocEvolves w a b)
    (hw : ∀ i, i < p.2.size → (∀ n al, p.2 ≠ .ints n al) →
      ¬ w (off + p.1 + i))
    (hp : LeafBytes (a.bytes.drop off) p) :
    LeafBytes (b.bytes.drop off) p := by
  have hLen : (b.bytes.drop off).length = (a.bytes.drop off).length := by
    rw [length_drop, length_drop, h.len]
  exact match p, hp, hw with
  | (d, .ints n al), hp, _ => by
    refine ⟨by rw [hLen]; exact hp.1, fun i hi => ?_⟩
    have h1 : InitAt a.bytes (off + (d + i)) :=
      (hp.2 i hi).congr (getElem?_drop a.bytes off (d + i)).symm
    exact (h.init h1).congr (getElem?_drop b.bytes off (d + i))
  | (d, .vec wi s), hp, hw => by
    refine ⟨by rw [hLen]; exact hp.1, ?_⟩
    rw [h.window off d 24 (fun i hi => hw i hi (fun _ _ he => by injection he))]
    exact hp.2
  | (d, .other ty n al), hp, hw => by
    refine ⟨by rw [hLen]; exact hp.1, ?_⟩
    rw [h.window off d n (fun i hi => hw i hi (fun _ _ he => by injection he))]
    exact hp.2

/-- A valid reference stays valid while memory evolves. -/
theorem PointsTo.ext {W : WriteSet} {B m : MemoryState} {mu : Bool}
    {ty : MirTy} {aid : AllocId} {off : Nat} (hExt : MemExt W B m)
    (h : PointsTo B W mu ty aid off) :
    PointsTo m W mu ty aid off := by
  exact match h with
  | ⟨a, lay, ls, vis, hp, ha, hl, hm, hal, hb, hLeaf, hWalk, hAcc⟩ => by
    exact match hExt.keep aid a ha with
    | ⟨b, hbf, hab⟩ => by
      have hNoW : ∀ p, p ∈ ls → ∀ i, i < p.2.size →
          (∀ n al, p.2 ≠ .ints n al) → ¬ W aid (off + p.1 + i) := by
        intro p hmem i hi hne
        have hp' := hAcc p hmem
        exact match p, hi, hne, hp' with
        | (_, .ints n al), _, hne, _ => by exact absurd rfl (hne n al)
        | (_, .vec _ _), hi, _, hp' => by exact hp'.1 i hi
        | (_, .other _ _ _), hi, _, hp' => by exact hp'.1 i hi
      have hWin : ∀ d l, (d, l) ∈ ls → (∀ n al, l ≠ .ints n al) →
          ((b.bytes.drop off).drop d).take l.size =
            ((a.bytes.drop off).drop d).take l.size :=
        fun d l hmem hne => hab.window off d l.size
          (fun i hi => hNoW (d, l) hmem i hi hne)
      have hSame : ∀ p, p ∈ ls → SameLeaf B m W mu (a.bytes.drop off)
          (b.bytes.drop off) p := by
        intro p hmem
        have hp' := hAcc p hmem
        exact match p, hmem, hp' with
        | (_, .ints _ _), _, _ => by exact True.intro
        | (d, .vec w s), hmem, _ => by
          exact hWin d (.vec w s) hmem (fun _ _ he => by injection he)
        | (d, .other ty n al), hmem, hp' => by
          exact ⟨hWin d (.other ty n al) hmem (fun _ _ he => by injection he),
            hp'.2, .inr ⟨fun _ _ h => by injection h,
              leavesPlain_mem (pointeeLeaves_plain hp) hmem⟩⟩
      exact match (bufWalk_run hExt id ls hSame hWalk (fun _ h => h)).2 with
      | ⟨vis', hWalk', _⟩ => by
        refine ⟨b, lay, ls, vis', hp, hbf, hab.live.trans hl,
          fun hmu => hab.mutab.trans (hm hmu), ?_, ?_, ?_, hWalk', ?_⟩
        · rw [isAligned_congr hab.align]
          exact hal
        · rw [hab.len]
          exact hb
        · intro p hmem
          exact (hLeaf p hmem).ext hab (hNoW p hmem)
        · intro p hmem
          have hp' := hAcc p hmem
          have hSame' := hSame p hmem
          exact match p, hp', hSame' with
          | (d, .ints n al), hp', _ => by exact hp'
          | (d, .vec w s), hp', hSame' => by
            refine ⟨hp'.1, fun hmu bp cap len b' hd => ?_⟩
            rw [show ((b.bytes.drop off).drop d).take 24 =
              ((a.bytes.drop off).drop d).take 24 from hSame'] at hd
            exact hp'.2 hmu bp cap len b' hd
          | (d, .other ty n al), hp', hSame' => by
            refine ⟨hp'.1, ?_⟩
            rw [hSame'.1]
            exact hp'.2.ext hExt hSame'.2.2 id

/-- A `&mut` reference is also a valid shared reference. -/
theorem PointsTo.shared {m : MemoryState} {W : WriteSet} {mu : Bool}
    {ty : MirTy} {aid : AllocId} {off : Nat} (h : PointsTo m W mu ty aid off) :
    PointsTo m W false ty aid off := by
  exact match h with
  | ⟨a, lay, ls, vis, hp, ha, hl, _, hal, hb, hLeaf, hWalk, hAcc⟩ => by
    have hSame : ∀ p, p ∈ ls → SameLeaf m m W mu (a.bytes.drop off)
        (a.bytes.drop off) p := by
      intro p hmem
      have hp' := hAcc p hmem
      exact match p, hp' with
      | (_, .ints _ _), _ => by exact True.intro
      | (_, .vec _ _), _ => by exact rfl
      | (_, .other _ _ _), hp' => by exact ⟨rfl, hp'.2, .inl rfl⟩
    exact match (bufWalk_run (.refl W m) (mu' := false) (fun h => by cases h)
        ls hSame hWalk (fun _ h => h)).2 with
    | ⟨vis', hWalk', _⟩ => by
      refine ⟨a, lay, ls, vis', hp, ha, hl, (fun h => by injection h), hal, hb,
        hLeaf, hWalk', fun p hmem => ?_⟩
      have hp' := hAcc p hmem
      exact match p, hp' with
      | (d, .ints n al), _ => by exact fun h => by injection h
      | (d, .vec w s), hp' => by exact ⟨hp'.1, fun h => by injection h⟩
      | (d, .other ty n al), hp' => by
        exact ⟨hp'.1, hp'.2.ext (.refl W m) (.inl rfl)
          (fun h => by injection h)⟩

/-! ## Borrowing a part of a pointee -/

/-- `ls` displaced by `d`. -/
@[expose] noncomputable def shiftLeaves (d : Nat) :
    List (Nat × Leaf) → List (Nat × Leaf)
  | [] => []
  | (e, l) :: ls => (d + e, l) :: shiftLeaves d ls

theorem mem_shiftLeaves {d e : Nat} {l : Leaf} :
    ∀ {ls : List (Nat × Leaf)}, (e, l) ∈ ls → (d + e, l) ∈ shiftLeaves d ls
  | _ :: _, .head _ => .head _
  | (_, _) :: _, .tail _ h => .tail _ (mem_shiftLeaves h)

theorem bufWalk_shift (m : MemoryState) (mu : Bool) (bs : List AllocByte)
    (d : Nat) : ∀ (ls : List (Nat × Leaf)) (vis : List AllocId),
      bufWalk m mu bs vis (shiftLeaves d ls) =
        bufWalk m mu (bs.drop d) vis ls
  | [], _ => rfl
  | (_, .ints _ _) :: ls, vis => bufWalk_shift m mu bs d ls vis
  | (e, .vec w s) :: ls, vis => by
    change bufWalk m mu bs vis ((d + e, .vec w s) :: shiftLeaves d ls) = _
    rw [bufWalk_vec, bufWalk_vec, drop_drop]
    induction decodeVecHandleV2 .little ((bs.drop (d + e)).take 24) with
    | none => rfl
    | some v =>
      cases v with
      | vec bp cap len =>
        dsimp only
        induction recEnterBufV2 m mu (fun _ _ _ => .error .unsupported) vis
            (.int w s) bp cap len with
        | error k => rfl
        | ok vis' => exact bufWalk_shift m mu bs d ls vis'
      | _ => rfl
  | (e, .other ty n al) :: ls, vis => by
    change bufWalk m mu bs vis ((d + e, .other ty n al) :: shiftLeaves d ls) =
      _
    rw [bufWalk_other, bufWalk_other, drop_drop]
    induction decodeValV2 profileV2TargetEndian ty
        ((bs.drop (d + e)).take n) with
    | error k => rfl
    | ok o =>
      induction o with
      | none => rfl
      | some v =>
        dsimp only
        induction ownWalk m mu ty v vis with
        | error k => rfl
        | ok vis' => exact bufWalk_shift m mu bs d ls vis'

/-- Structural equality of leaves. -/
@[expose] noncomputable def leafBeq : Nat × Leaf → Nat × Leaf → Bool
  | (d, .ints n a), (d', .ints n' a') =>
    Nat.beq d d' && Nat.beq n n' && Nat.beq a a'
  | (d, .vec w s), (d', .vec w' s') =>
    Nat.beq d d' && IntWidth.beq w w' && (s == s')
  | (d, .other ty n a), (d', .other ty' n' a') =>
    Nat.beq d d' && MirTy.beq ty ty' && Nat.beq n n' && Nat.beq a a'
  | _, _ => false

theorem leafBeq_eq {p q : Nat × Leaf} (h : leafBeq p q = true) : p = q := by
  exact match p, q, h with
  | (d, .ints n a), (d', .ints n' a'), h => by
    have h1 := bool_and_left h
    rw [nat_eq_of_beq (bool_and_left h1), nat_eq_of_beq (bool_and_right h1),
      nat_eq_of_beq (bool_and_right h)]
  | (d, .vec w s), (d', .vec w' s'), h => by
    have h1 := bool_and_left h
    rw [nat_eq_of_beq (bool_and_left h1),
      intWidth_eq_of_beq (bool_and_right h1),
      eq_of_beq (bool_and_right h)]
  | (d, .other ty n a), (d', .other ty' n' a'), h => by
    have h1 := bool_and_left h
    have h2 := bool_and_left h1
    rw [nat_eq_of_beq (bool_and_left h2),
      mirTy_beq_sound _ _ (bool_and_right h2),
      nat_eq_of_beq (bool_and_right h1), nat_eq_of_beq (bool_and_right h)]

/-- `xs` starts `ys`. -/
@[expose] noncomputable def isPrefixLeaves :
    List (Nat × Leaf) → List (Nat × Leaf) → Bool
  | [], _ => true
  | x :: xs, y :: ys => leafBeq x y && isPrefixLeaves xs ys
  | _ :: _, [] => false

/-- `xs` occurs in `ys` as a contiguous block. -/
@[expose] noncomputable def hasBlock (xs : List (Nat × Leaf)) :
    List (Nat × Leaf) → Bool
  | [] => isPrefixLeaves xs []
  | y :: ys => isPrefixLeaves xs (y :: ys) || hasBlock xs ys

theorem isPrefixLeaves_spec :
    ∀ {xs ys : List (Nat × Leaf)}, isPrefixLeaves xs ys = true →
      ∃ post, ys = xs ++ post
  | [], ys, _ => ⟨ys, rfl⟩
  | x :: xs, y :: ys, h => by
    have h1 := leafBeq_eq (bool_and_left h)
    exact match isPrefixLeaves_spec (xs := xs) (ys := ys)
          (bool_and_right h) with
    | ⟨post, hp⟩ => by
      subst h1
      subst hp
      exact ⟨post, rfl⟩
  | _ :: _, [], h => by injection h

theorem hasBlock_spec {xs : List (Nat × Leaf)} :
    ∀ {ys : List (Nat × Leaf)}, hasBlock xs ys = true →
      ∃ pre post, ys = pre ++ (xs ++ post)
  | [], h => by
    exact match isPrefixLeaves_spec (xs := xs) h with
    | ⟨post, hp⟩ => by exact ⟨[], post, hp⟩
  | y :: ys, h => by
    induction (bool_or_eq_true_iff _ _).mp h with
    | inl h1 =>
      exact match isPrefixLeaves_spec h1 with
      | ⟨post, hp⟩ => by exact ⟨[], post, hp⟩
    | inr h1 =>
      exact match hasBlock_spec (ys := ys) h1 with
      | ⟨pre, post, hp⟩ => by exact ⟨y :: pre, post, congrArg (y :: ·) hp⟩

/-- Whether a `ty'` at displacement `d` is a part of `ty`. -/
@[expose] noncomputable def isPart (ty : MirTy) (d : Nat) (ty' : MirTy) :
    Bool :=
  match pointeeLeaves ty, pointeeLeaves ty' with
  | some (lay, ls), some (lay', ls') =>
    Nat.ble (d + lay'.size) lay.size && Nat.ble lay'.alignLog2 lay.alignLog2 &&
      alignedTo d lay'.alignLog2 && hasBlock (shiftLeaves d ls') ls
  | _, _ => false

theorem isAligned_add {a : Allocation} {off d al al' : Nat}
    (h : isAligned a off al = true) (hle : al' ≤ al)
    (hd : alignedTo d al' = true) : isAligned a (off + d) al' = true := by
  have h1 := bool_and_left h
  have h2 : alignedTo off al = true := bool_and_right h
  unfold isAligned
  rw [nat_ble_true (Nat.le_trans hle ((nat_ble_iff _ _).mp h1)),
    mod_add_of_mod_zero (nat_eq_of_beq (alignedTo_mono hle h2))
      (nat_eq_of_beq hd)]
  rfl

theorem add_le_sub_of_add_add_le {d e n c : Nat} (h : d + e + n ≤ c) :
    e + n ≤ c - d := by
  rw [Nat.add_assoc] at h
  exact le_sub_of_add_le h

theorem LeafBytes.unshift {bs : List AllocByte} {d e : Nat} {l : Leaf}
    (h : LeafBytes bs (d + e, l)) : LeafBytes (bs.drop d) (e, l) := by
  induction l with
  | ints n al =>
    refine ⟨by rw [length_drop]; exact add_le_sub_of_add_add_le h.1,
      fun i hi => ?_⟩
    refine (h.2 i hi).congr ?_
    rw [getElem?_drop, Nat.add_assoc]
  | vec w s =>
    refine ⟨by rw [length_drop]; exact add_le_sub_of_add_add_le h.1, ?_⟩
    rw [drop_drop]
    exact h.2
  | other ty n al =>
    refine ⟨by rw [length_drop]; exact add_le_sub_of_add_add_le h.1, ?_⟩
    rw [drop_drop]
    exact h.2

theorem LeafAccess.unshift {m : MemoryState} {W : WriteSet} {mu : Bool}
    {bs : List AllocByte} {aid : AllocId} {off d e : Nat} {l : Leaf}
    (h : LeafAccess m W mu bs aid off (d + e, l)) :
    LeafAccess m W mu (bs.drop d) aid (off + d) (e, l) := by
  induction l with
  | ints n al =>
    intro hmu i hi
    have := h hmu i hi
    rw [← Nat.add_assoc] at this
    exact this
  | vec w s =>
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h.1 i hi
      rw [← Nat.add_assoc] at this
      exact this
    · rw [drop_drop]
      exact h.2
  | other ty n al =>
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h.1 i hi
      rw [← Nat.add_assoc] at this
      exact this
    · rw [drop_drop]
      exact h.2

/-- A borrowed part of a valid pointee is valid. -/
theorem PointsTo.part {m : MemoryState} {W : WriteSet} {mu : Bool}
    {ty ty' : MirTy} {aid : AllocId} {off d : Nat}
    (h : PointsTo m W mu ty aid off) (hPart : isPart ty d ty' = true) :
    PointsTo m W mu ty' aid (off + d) := by
  exact match h with
  | ⟨a, lay, ls, vis, hp, ha, hl, hm, hal, hb, hLeaf, hWalk, hAcc⟩ => by
    unfold isPart at hPart
    rw [hp] at hPart
    induction hp' : pointeeLeaves ty' with
    | none => rw [hp'] at hPart; injection hPart
    | some q =>
      induction q with
      | mk lay' ls' =>
        rw [hp'] at hPart
        have h1 := bool_and_left hPart
        have h2 := bool_and_left h1
        have hFit : d + lay'.size ≤ lay.size :=
          (nat_ble_iff _ _).mp (bool_and_left h2)
        exact match hasBlock_spec (bool_and_right hPart) with
        | ⟨pre, post, hEq⟩ => by
          have hMem : ∀ e l, (e, l) ∈ ls' → (d + e, l) ∈ ls := by
            intro e l hm
            rw [hEq]
            exact mem_append_right pre
              (mem_append_left post (mem_shiftLeaves hm))
          have hW : ∃ vis', bufWalk m mu (a.bytes.drop (off + d)) [aid] ls' =
              .ok vis' := by
            rw [hEq, bufWalk_append] at hWalk
            induction h3 : bufWalk m mu (a.bytes.drop off) [aid] pre with
            | error k => rw [h3] at hWalk; injection hWalk
            | ok v1 =>
              rw [h3] at hWalk
              dsimp only at hWalk
              rw [bufWalk_append] at hWalk
              induction h4 : bufWalk m mu (a.bytes.drop off) v1
                  (shiftLeaves d ls') with
              | error k => rw [h4] at hWalk; injection hWalk
              | ok v2 =>
                have h5 := (bufWalk_sub pre h3 (fun _ h => h)).1
                exact match (bufWalk_sub (shiftLeaves d ls') h4 h5).2 with
                | ⟨r0, h6, _⟩ => by
                  rw [bufWalk_shift, drop_drop] at h6
                  exact ⟨r0, h6⟩
          exact match hW with
          | ⟨vis', hVis'⟩ => by
            refine ⟨a, lay', ls', vis', hp', ha, hl, hm,
              isAligned_add hal ((nat_ble_iff _ _).mp (bool_and_right h2))
                (bool_and_right h1), ?_, ?_, hVis', ?_⟩
            · rw [Nat.add_assoc]
              exact Nat.le_trans (Nat.add_le_add_left hFit off) hb
            · intro q hq
              induction q with
              | mk e l =>
                have := (hLeaf _ (hMem e l hq)).unshift
                rw [drop_drop] at this
                exact this
            · intro q hq
              induction q with
              | mk e l =>
                have := (hAcc _ (hMem e l hq)).unshift
                rw [drop_drop] at this
                exact this

end Anneal.AutoV2
