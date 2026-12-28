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
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Load

public section

/-!
# `Vec` access behind a reference (`Anneal.AutoV2.VecAccess`)

A valid reference to a `Vec` of integers can be read, and indexing it yields a
valid reference to an element or panics.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The handle of a `Vec` behind a valid reference. -/
structure VecAt (B m : MemoryState) (W : WriteSet) (mu : Bool) (w : IntWidth)
    (s : Bool) (aid : AllocId) (off : Nat) (bp : PtrVal) (cap len : UInt64) :
    Prop where
  /-- The handle loads from the current memory. -/
  load : loadIndirectV2 m (.vec (.int w s)) ⟨aid, off⟩ =
    .ok (some (.vec bp cap len))
  /-- The buffer is valid in the snapshot. -/
  buf : BufOk B mu w bp cap.toNat len.toNat
  /-- The frame may write the elements behind a `&mut`. -/
  write : mu = true → ∀ b, bp.allocId = some b →
    ∀ i, i < len.toNat * (intLayout w).size → W b (bp.offsetBytes.toNat + i)
  /-- The capacity is addressable. -/
  small : Nat.blt cap.toNat isizeMaxBytes = true

theorem PointsTo.vecAt {B m : MemoryState} {W : WriteSet} {mu : Bool}
    {w : IntWidth} {s : Bool} {aid : AllocId} {off : Nat}
    (h : PointsTo B W mu (.vec (.int w s)) aid off) (hExt : MemExt W B m) :
    ∃ bp cap len, VecAt B m W mu w s aid off bp cap len := by
  exact match h with
  | ⟨a, lay, ls, vis, hp, ha, hl, hm, hal, hb, hLeaf, hWalk, hAcc⟩ => by
    have hInv := pointeeLeaves_inv hp
    have hLay := hInv.1
    have hLs := hInv.2.1
    injection hLs with hLs
    subst hLs
    have hBytes := hLeaf _ (.head _)
    have hA := hAcc _ (.head _)
    exact match hBytes with
    | ⟨_, bp, cap, len, hDec⟩ => by
      exact match hExt.keep aid a ha with
      | ⟨b, hb', hEv⟩ => by
        have hWin := hEv.window off 0 24 hA.1
        have hSmall : Nat.blt cap.toNat isizeMaxBytes = true := by
          exact match decodeVecHandle_inv hDec with
          | ⟨_, _, _, hv, _, hc⟩ => by
            injection hv with _ hc' _
            subst hc'
            exact hc
        refine ⟨bp, cap, len, ?_, ?_, ?_, hSmall⟩
        · have hSz : lay.size = 24 := by
            have : layoutOfTyV2 (.vec (.int w s)) = some ⟨24, 3⟩ := by
              cases w <;> cases s <;> rfl
            rw [this] at hLay
            injection hLay with hLay
            rw [← hLay]
          have hAl : lay.alignLog2 = 3 := by
            have : layoutOfTyV2 (.vec (.int w s)) = some ⟨24, 3⟩ := by
              cases w <;> cases s <;> rfl
            rw [this] at hLay
            injection hLay with hLay
            rw [← hLay]
          unfold loadIndirectV2
          rw [hLay]
          dsimp only
          rw [readBytes_ok hb' (hEv.live.trans hl)
            (by rw [isAligned_congr hEv.align]; exact hal)
            (by rw [hEv.len]; exact hb), hSz]
          dsimp only
          have hWin' : (b.bytes.drop off).take 24 =
              ((a.bytes.drop off).drop 0).take 24 := hWin
          rw [hWin']
          have hLen : (((a.bytes.drop off).drop 0).take 24).length = 24 := by
            rw [hSz] at hb
            exact length_window a.bytes hb
          rw [decode_vec_eq, hLen, hDec]
          rfl
        · rw [bufWalk_vec, hDec] at hWalk
          dsimp only at hWalk
          rw [recEnterBuf_int_eq] at hWalk
          cases h1 : enterVis [aid] bp with
          | none => rw [h1] at hWalk; injection hWalk
          | some vis' =>
            rw [h1] at hWalk
            dsimp only at hWalk
            cases h2 : ownedHeapBufValidInMem B mu (.int w s) bp cap len with
            | error k => rw [h2] at hWalk; injection hWalk
            | ok u => exact bufOk_of_ownedBuf h2
        · intro hmu bid hbid i hi
          exact hA.2 hmu bp cap len bid hDec hbid i hi

section
variable {B m : MemoryState} {W : WriteSet} {mu : Bool} {w : IntWidth}
  {s : Bool} {aid : AllocId} {o : UInt64} {bp : PtrVal} {cap len : UInt64}

/-- The semantics reads the same handle. -/
theorem VecAt.read (hv : VecAt B m W mu w s aid o.toNat bp cap len)
    (h : PointsTo B W mu (.vec (.int w s)) aid o.toNat) (hExt : MemExt W B m)
    (rm : Bool) (hrm : rm = true → mu = true) :
    readVecFromRef m rm (.int w s) ⟨some aid, o, .isize⟩ =
      .ok ⟨.int w s, bp, cap, len⟩ := by
  have hOwned : isOwnedDataTyV2 (.int w s) = true := by
    cases w <;> cases s <;> rfl
  have hElem : isVectorElementV2 (.int w s) = true := by
    unfold isVectorElementV2
    rw [hOwned]
    rfl
  have hB : BufOk m rm w bp cap.toNat len.toNat := by
    have h1 := hv.buf.ext hExt
    cases rm with
    | false => exact h1.shared
    | true =>
      rw [hrm rfl] at h1
      exact h1
  have hR : refValidInMem m (if rm then Mutability.mut else .shared)
      (.vec (.int w s)) (.ptr ⟨some aid, o, .isize⟩) = .ok () := by
    have h1 := h.ext hExt
    cases rm with
    | false => exact PointsTo.refValid (rm := .shared) .isize h1.shared
    | true =>
      rw [hrm rfl] at h1
      exact PointsTo.refValid (rm := .mut) .isize h1
  unfold readVecFromRef
  rw [hElem]
  dsimp only
  rw [hR]
  dsimp only
  rw [hv.load]
  dsimp only
  unfold vecRefValidInMem vecBufferValidInMem
  dsimp only
  rw [hElem, hv.small, ownedBuf_of_bufOk s hB]
  rfl

/-- An element of the buffer. -/
theorem VecAt.elem (hv : VecAt B m W mu w s aid o.toNat bp cap len)
    (hExt : MemExt W B m) {i : Nat} (hi : i < len.toNat) :
    ∃ b oo, ptrAdvanceElem m (intLayout w).size bp i =
        .ok ⟨some b, oo, .isize⟩ ∧
      PointsTo B W mu (.int w s) b oo.toNat := by
  exact match hv.buf with
  | ⟨hw, hle, hcap, hor⟩ => by
    induction hor with
    | inl hz =>
      rw [hz.1] at hle
      exact absurd (Nat.lt_of_lt_of_le hi hle) (Nat.not_lt_zero _)
    | inr hn =>
      exact match hn with
      | ⟨_, b, a, hb, ha, hl, hm, h0, hLen, hAl, hInit⟩ => by
        exact match hExt.keep b a ha with
        | ⟨a', ha', hEv⟩ => by
          have hLe : i * (intLayout w).size + (intLayout w).size ≤
              len.toNat * (intLayout w).size := mul_add_le_mul hi
          have hLe2 : len.toNat * (intLayout w).size ≤ a.bytes.length := by
            rw [hLen]
            exact Nat.mul_le_mul_right _ hle
          have hEnd := Nat.le_trans hLe hLe2
          have hIn : i * (intLayout w).size ≤ a.bytes.length :=
            Nat.le_trans (Nat.le_add_right _ _) hEnd
          have hSm : a.bytes.length < isizeMaxBytes := by
            rw [hLen]
            exact hcap
          have hDelta : i * (intLayout w).size < isizeMaxBytes :=
            Nat.lt_of_le_of_lt hIn hSm
          have hTo : (UInt64.ofNat (0 + i * (intLayout w).size)).toNat =
              i * (intLayout w).size := by
            rw [Nat.zero_add]
            exact toNat_uint64_ofNat_lt
              (Nat.lt_trans hDelta (by decide))
          refine ⟨b, UInt64.ofNat (0 + i * (intLayout w).size), ?_, ?_⟩
          · unfold ptrAdvanceElem ptrAddInMem
            rw [intLayout_size_ne, hb]
            dsimp only
            rw [nat_blt_true hDelta]
            have hf : findAllocation b m.allocations = some a' := ha'
            rw [hf]
            dsimp only
            rw [hEv.live, hl, hEv.len, h0, Nat.zero_add, nat_ble_true hIn]
            exact match bp, hb, hw with
            | ⟨_, oo, ww⟩, hb, hw => by
              dsimp only at hb hw
              subst hb
              subst hw
              rfl
          · rw [hTo]
            refine ⟨a, intLayout w, _, [b], pointeeLeaves_int w s, ha, hl, hm,
              ?_, hEnd, ?_, rfl, ?_⟩
            · have h1 := isAligned_add (d := i * (intLayout w).size)
                (isAligned_zero hAl) (Nat.le_refl _) (intSize_dvd w i)
              rw [Nat.zero_add] at h1
              exact h1
            · intro p hp
              cases hp with
              | tail _ h => cases h
              | head =>
                refine ⟨?_, fun j hj => ?_⟩
                · rw [Nat.zero_add, length_drop]
                  exact le_sub_of_add_le hEnd
                · refine (hInit (i * (intLayout w).size + j)
                    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hLe)).congr
                      ?_
                  rw [getElem?_drop, Nat.zero_add]
            · intro p hp
              cases hp with
              | tail _ h => cases h
              | head =>
                intro hmu j hj
                have h1 := hv.write hmu b hb (i * (intLayout w).size + j)
                  (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hLe)
                rw [h0, Nat.zero_add] at h1
                rw [Nat.add_zero]
                exact h1

/-- The elements of the buffer as a slice. -/
theorem VecAt.slice (hv : VecAt B m W mu w s aid o.toNat bp cap len) :
    SliceTo B W mu w bp len := by
  exact match hv.buf with
  | ⟨hw, hle, hcap, hor⟩ => by
    have hSz : len.toNat * (intLayout w).size < isizeMaxBytes :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hcap
    refine ⟨hw, hSz, ?_⟩
    induction hor with
    | inl hz =>
      have hLen0 : len.toNat = 0 :=
        Nat.le_antisymm (by rw [← hz.1]; exact hle) (Nat.zero_le _)
      have hNone : ∀ {i : Nat}, ¬ i < len.toNat * (intLayout w).size := by
        intro i hi
        rw [hLen0, Nat.zero_mul] at hi
        exact Nat.not_lt_zero _ hi
      have hZ := hz.2
      unfold zeroCapPtrValidInMem at hZ
      cases hb : bp.allocId with
      | none =>
        rw [hb] at hZ
        dsimp only at hZ
        cases hg : (Nat.beq bp.offsetBytes.toNat 0 ||
            !Nat.beq (Nat.mod bp.offsetBytes.toNat
              (Nat.pow 2 (intLayout w).alignLog2)) 0) with
        | true => rw [hg] at hZ; injection hZ
        | false =>
          have h1 := bool_or_eq_false hg
          refine .inl ⟨rfl, hLen0, fun h0 => ?_, ?_⟩
          · have h2 := h1.1
            rw [h0] at h2
            injection h2
          · unfold alignedTo
            cases h3 : Nat.beq (Nat.mod bp.offsetBytes.toNat
                (Nat.pow 2 (intLayout w).alignLog2)) 0 with
            | true => rfl
            | false => rw [h3] at h1; injection h1.2
      | some b =>
        rw [hb] at hZ
        dsimp only at hZ
        cases hf : findAllocation b B.allocations with
        | none => rw [hf] at hZ; injection hZ
        | some a =>
          rw [hf] at hZ
          dsimp only at hZ
          cases h1 : a.live with
          | false => rw [h1] at hZ; injection hZ
          | true =>
            cases h2 : isInBounds a bp.offsetBytes.toNat 0 with
            | false => rw [h1, h2] at hZ; injection hZ
            | true =>
              cases h3 : isAligned a bp.offsetBytes.toNat
                  (intLayout w).alignLog2 with
              | false => rw [h1, h2, h3] at hZ; injection hZ
              | true =>
                refine .inr ⟨b, a, rfl, hf, h1, fun _ hp => ?_, h3, ?_,
                  fun i hi => absurd hi hNone,
                  fun _ i hi => absurd hi hNone⟩
                · rw [hLen0] at hp
                  exact absurd hp (Nat.lt_irrefl 0)
                · rw [hLen0, Nat.zero_mul]
                  exact (nat_ble_iff _ _).mp h2
    | inr hn =>
      exact match hn with
      | ⟨_, b, a, hb, ha, hl, hm, h0, hLen, hAl, hInit⟩ => by
        refine .inr ⟨b, a, hb, ha, hl, fun hmu _ => hm hmu, ?_, ?_, ?_, ?_⟩
        · rw [h0]
          exact isAligned_zero hAl
        · rw [h0, Nat.zero_add, hLen]
          exact Nat.mul_le_mul_right _ hle
        · intro i hi
          rw [h0, Nat.zero_add]
          exact hInit i hi
        · intro hmu i hi
          exact hv.write hmu b hb i hi

end

end Anneal.AutoV2
