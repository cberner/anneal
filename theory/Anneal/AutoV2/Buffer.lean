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

public section

/-!
# `Vec` buffers of integers (`Anneal.AutoV2.Buffer`)

`BufOk` restates `ownedHeapBufValidInMem` for integer elements as a proposition
(`ownedBuf_iff`) that survives evolution of memory (`BufOk.ext`).
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The buffer of a `Vec` with integer elements of width `w` is valid. -/
@[expose] def BufOk (m : MemoryState) (mu : Bool) (w : IntWidth) (p : PtrVal)
    (cap len : Nat) : Prop :=
  p.width = .isize ∧ len ≤ cap ∧ cap * (intLayout w).size < isizeMaxBytes ∧
  ((cap = 0 ∧
      zeroCapPtrValidInMem m (intLayout w).alignLog2 p = .ok ()) ∨
    (0 < cap ∧ ∃ aid a, p.allocId = some aid ∧ look m aid = some a ∧
      a.live = true ∧ (mu = true → a.mutability = .mut) ∧
      p.offsetBytes.toNat = 0 ∧
      a.bytes.length = cap * (intLayout w).size ∧
      a.alignLog2 = (intLayout w).alignLog2 ∧
      ∀ i, i < len * (intLayout w).size → InitAt a.bytes i))

theorem intLayout_size_ne (w : IntWidth) :
    Nat.beq (intLayout w).size 0 = false := by
  cases w <;> rfl

theorem isAligned_zero {a : Allocation} {al : Nat} (h : a.alignLog2 = al) :
    isAligned a 0 al = true := by
  unfold isAligned
  rw [h, nat_ble_true (Nat.le_refl _), nat_zero_mod]
  rfl

theorem heapBuf_eq (m : MemoryState) (mu : Bool) (w : IntWidth) (s : Bool)
    (p : PtrVal) (cap len : UInt64) :
    heapBufValidInMem m mu (.int w s) p cap len =
      if !IntWidth.beq p.width .isize then .error .unsupported
      else if !Nat.beq (intLayout w).size 0 &&
          !Nat.ble len.toNat cap.toNat then .error .undefined
      else if !Nat.blt (cap.toNat * (intLayout w).size) isizeMaxBytes then
        .error .undefined
      else if Nat.beq (intLayout w).size 0 then
        match zeroCapPtrValidInMem m (intLayout w).alignLog2 p with
        | .error k => .error k
        | .ok () =>
          if Nat.beq len.toNat 0 then .ok ()
          else match decodeValV2 profileV2TargetEndian (.int w s) [] with
            | .ok (some _) => .ok ()
            | .ok none => .error .undefined
            | .error k => .error k
      else if Nat.beq cap.toNat 0 then
        zeroCapPtrValidInMem m (intLayout w).alignLog2 p
      else match p.allocId with
        | none => .error .undefined
        | some aid =>
          match look m aid with
          | none => .error .undefined
          | some a =>
            if !a.live || !isInBounds a p.offsetBytes.toNat
                  (cap.toNat * (intLayout w).size) ||
                !isAligned a p.offsetBytes.toNat (intLayout w).alignLog2 then
              .error .undefined
            else if mu && !Mutability.beq a.mutability .mut then
              .error .undefined
            else if !isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take
                (len.toNat * (intLayout w).size)) then .error .undefined
            else .ok () := rfl

theorem ownedBuf_eq (m : MemoryState) (mu : Bool) (w : IntWidth) (s : Bool)
    (p : PtrVal) (cap len : UInt64) :
    ownedHeapBufValidInMem m mu (.int w s) p cap len =
      match heapBufValidInMem m mu (.int w s) p cap len with
      | .error k => .error k
      | .ok () =>
        if Nat.beq (intLayout w).size 0 || Nat.beq cap.toNat 0 then .ok ()
        else match p.allocId with
          | none => .error .undefined
          | some aid =>
            match look m aid with
            | none => .error .undefined
            | some a =>
              if !Nat.beq p.offsetBytes.toNat 0 ||
                  !Nat.beq a.bytes.length
                    (cap.toNat * (intLayout w).size) ||
                  !Nat.beq a.alignLog2 (intLayout w).alignLog2 then
                .error .undefined
              else .ok () := rfl

/-- The mutability guard of the memory checks. -/
theorem mut_of_guard {mu : Bool} {m : Mutability}
    (h : (mu && !Mutability.beq m .mut) = false) : mu = true → m = .mut := by
  intro hmu
  subst hmu
  cases m <;> first | rfl | injection h

theorem guard_of_mut {mu : Bool} {m : Mutability}
    (h : mu = true → m = .mut) : (mu && !Mutability.beq m .mut) = false := by
  cases mu with
  | false => rfl
  | true => rw [h rfl]; rfl

/-- `ownedHeapBufValidInMem` on integer elements implies `BufOk`. -/
theorem bufOk_of_ownedBuf {m : MemoryState} {mu : Bool} {w : IntWidth}
    {s : Bool} {p : PtrVal} {cap len : UInt64}
    (h : ownedHeapBufValidInMem m mu (.int w s) p cap len = .ok ()) :
    BufOk m mu w p cap.toNat len.toNat := by
  rw [ownedBuf_eq] at h
  cases hh : heapBufValidInMem m mu (.int w s) p cap len with
  | error k => rw [hh] at h; injection h
  | ok u =>
    rw [hh] at h
    rw [heapBuf_eq] at hh
    dsimp only at h
    cases h1 : IntWidth.beq p.width .isize with
    | false => rw [h1] at hh; injection hh
    | true =>
      rw [h1] at hh
      rw [intLayout_size_ne] at hh h
      cases h2 : Nat.ble len.toNat cap.toNat with
      | false => rw [h2] at hh; injection hh
      | true =>
        rw [h2] at hh
        cases h3 : Nat.blt (cap.toNat * (intLayout w).size) isizeMaxBytes with
        | false => rw [h3] at hh; injection hh
        | true =>
          rw [h3] at hh
          refine ⟨intWidth_eq_of_beq h1, (nat_ble_iff _ _).mp h2,
            (nat_blt_iff _ _).mp h3, ?_⟩
          cases h4 : Nat.beq cap.toNat 0 with
          | true =>
            rw [h4] at hh
            exact .inl ⟨nat_eq_of_beq h4, hh⟩
          | false =>
            rw [h4] at hh h
            refine .inr ⟨Nat.pos_of_ne_zero (fun he => by
              rw [he] at h4; injection h4), ?_⟩
            cases h5 : p.allocId with
            | none => rw [h5] at hh; injection hh
            | some aid =>
              rw [h5] at hh h
              dsimp only at hh h
              cases h6 : look m aid with
              | none => rw [h6] at hh; injection hh
              | some a =>
                rw [h6] at hh h
                dsimp only at hh h
                cases h7 : Nat.beq p.offsetBytes.toNat 0 with
                | false => rw [h7] at h; injection h
                | true =>
                  rw [h7] at h
                  cases h8 : Nat.beq a.bytes.length
                      (cap.toNat * (intLayout w).size) with
                  | false => rw [h8] at h; injection h
                  | true =>
                    rw [h8] at h
                    cases h9 : Nat.beq a.alignLog2 (intLayout w).alignLog2 with
                    | false => rw [h9] at h; injection h
                    | true =>
                      have hoff := nat_eq_of_beq h7
                      rw [hoff] at hh
                      cases h10 : a.live with
                      | false => rw [h10] at hh; injection hh
                      | true =>
                        rw [h10] at hh
                        cases h11 : isInBounds a 0
                            (cap.toNat * (intLayout w).size) with
                        | false => rw [h11] at hh; injection hh
                        | true =>
                          rw [h11] at hh
                          cases h12 : isAligned a 0 (intLayout
                          w).alignLog2 with
                          | false => rw [h12] at hh; injection hh
                          | true =>
                            rw [h12] at hh
                            cases h13 : (mu &&
                                !Mutability.beq a.mutability .mut) with
                            | true => rw [h13] at hh; injection hh
                            | false =>
                              rw [h13] at hh
                              cases h14 : isSliceAllInit ((a.bytes.drop 0).take
                                  (len.toNat * (intLayout w).size)) with
                              | false => rw [h14] at hh; injection hh
                              | true =>
                                have hlen := nat_eq_of_beq h8
                                have hle : 0 + len.toNat *
                                    (intLayout w).size ≤ a.bytes.length := by
                                  rw [Nat.zero_add, hlen]
                                  exact Nat.mul_le_mul_right _
                                    ((nat_ble_iff _ _).mp h2)
                                refine ⟨aid, a, rfl, h6, h10,
                                  mut_of_guard h13, hoff, hlen,
                                  nat_eq_of_beq h9, fun i hi => ?_⟩
                                · have := (isSliceAllInit_window_iff a.bytes
                                    hle).mp h14 i hi
                                  rw [Nat.zero_add] at this
                                  exact this

/-- `BufOk` implies `ownedHeapBufValidInMem` on integer elements. -/
theorem ownedBuf_of_bufOk {m : MemoryState} {mu : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : UInt64} (s : Bool)
    (h : BufOk m mu w p cap.toNat len.toNat) :
    ownedHeapBufValidInMem m mu (.int w s) p cap len = .ok () := by
  exact match h with
  | ⟨hw, hle, hcap, hor⟩ => by
    have hHead : IntWidth.beq p.width .isize = true := by rw [hw]; rfl
    induction hor with
    | inl hz =>
      exact match hz with
      | ⟨hz0, hzc⟩ => by
        have hh : heapBufValidInMem m mu (.int w s) p cap len = .ok () := by
          rw [heapBuf_eq, hHead, intLayout_size_ne, nat_ble_true hle,
            nat_blt_true hcap, hz0]
          exact hzc
        rw [ownedBuf_eq, hh, hz0, intLayout_size_ne]
        rfl
    | inr hs =>
      exact match hs with
      | ⟨hpos, aid, a, hp, ha, hl, hm, ho, hlen, hal, hi⟩ => by
        have hcz : Nat.beq cap.toNat 0 = false := by
          cases hb : Nat.beq cap.toNat 0 with
          | false => rfl
          | true =>
            rw [nat_eq_of_beq hb] at hpos
            exact absurd hpos (Nat.lt_irrefl _)
        have hle' : 0 + len.toNat * (intLayout w).size ≤ a.bytes.length := by
          rw [Nat.zero_add, hlen]
          exact Nat.mul_le_mul_right _ hle
        have hInit : isSliceAllInit ((a.bytes.drop 0).take
            (len.toNat * (intLayout w).size)) = true := by
          refine (isSliceAllInit_window_iff a.bytes hle').mpr (fun i hlt => ?_)
          rw [Nat.zero_add]
          exact hi i hlt
        have hB : isInBounds a 0 (cap.toNat * (intLayout w).size) = true := by
          unfold isInBounds
          rw [Nat.zero_add, hlen]
          exact nat_ble_true (Nat.le_refl _)
        have hh : heapBufValidInMem m mu (.int w s) p cap len = .ok () := by
          rw [heapBuf_eq, hHead, intLayout_size_ne, nat_ble_true hle,
            nat_blt_true hcap, hcz, hp]
          dsimp only
          rw [ha]
          dsimp only
          rw [hl, ho, hB, isAligned_zero hal, guard_of_mut hm, hInit]
          rfl
        rw [ownedBuf_eq, hh, hcz, intLayout_size_ne, hp]
        dsimp only
        rw [ha]
        dsimp only
        rw [ho, hlen, hal, nat_beq_refl, nat_beq_refl, nat_beq_refl]
        rfl

theorem zeroCap_ext {W : WriteSet} {B m : MemoryState} {al : Nat} {p : PtrVal}
    (hExt : MemExt W B m)
    (h : zeroCapPtrValidInMem B al p = .ok ()) :
    zeroCapPtrValidInMem m al p = .ok () := by
  unfold zeroCapPtrValidInMem at h
  unfold zeroCapPtrValidInMem
  cases hp : p.allocId with
  | none => rw [hp] at h; exact h
  | some aid =>
    rw [hp] at h
    dsimp only at h
    dsimp only
    cases ha : findAllocation aid B.allocations with
    | none => rw [ha] at h; injection h
    | some a =>
      rw [ha] at h
      exact match hExt.keep aid a ha with
      | ⟨b, hb, hab⟩ => by
        have hb' : findAllocation aid m.allocations = some b := hb
        rw [hb']
        dsimp only at h
        dsimp only
        rw [hab.live, isAligned_congr hab.align]
        unfold isInBounds at h
        unfold isInBounds
        rw [hab.len]
        exact h

/-- A valid buffer stays valid while memory evolves. -/
theorem BufOk.ext {W : WriteSet} {B m : MemoryState} {mu : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : Nat} (hExt : MemExt W B m)
    (h : BufOk B mu w p cap len) : BufOk m mu w p cap len := by
  exact match h with
  | ⟨hw, hle, hcap, hor⟩ => by
    refine ⟨hw, hle, hcap, ?_⟩
    induction hor with
    | inl hz => exact .inl ⟨hz.1, zeroCap_ext hExt hz.2⟩
    | inr hs =>
      exact match hs with
      | ⟨hpos, aid, a, hp, ha, hl, hm, ho, hlen, hal, hi⟩ => by
        exact match hExt.keep aid a ha with
        | ⟨b, hb, hab⟩ => by
          exact .inr ⟨hpos, aid, b, hp, hb, hab.live.trans hl,
            fun hmu => hab.mutab.trans (hm hmu), ho, hab.len.trans hlen,
            hab.align.trans hal, fun i hlt => hab.init (hi i hlt)⟩

theorem BufOk.shared {m : MemoryState} {mu : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : Nat} (h : BufOk m mu w p cap len) :
    BufOk m false w p cap len := by
  exact match h with
  | ⟨hw, hle, hcap, hor⟩ => by
    refine ⟨hw, hle, hcap, ?_⟩
    induction hor with
    | inl hz => exact .inl hz
    | inr hs =>
      exact match hs with
      | ⟨hpos, aid, a, hp, ha, hl, _, hrest⟩ => by
        exact .inr ⟨hpos, aid, a, hp, ha, hl, (fun h => by injection h), hrest⟩

/-- Record the allocation of a buffer as entered, unless it already was. -/
@[expose] noncomputable def enterVis (vis : List AllocId) (p : PtrVal) :
    Option (List AllocId) :=
  match p.allocId with
  | some aid =>
    if allocIdListContains aid vis then none else some (aid :: vis)
  | none => some vis

/-- `recEnterBufV2` on integer elements: the buffer is valid and its
allocation was not entered before. -/
theorem recEnterBuf_int_eq (m : MemoryState) (mu : Bool)
    (hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
    (vis : List AllocId) (w : IntWidth) (s : Bool) (p : PtrVal)
    (cap len : UInt64) :
    recEnterBufV2 m mu hr vis (.int w s) p cap len =
      match enterVis vis p with
      | none => .error .undefined
      | some vis' =>
        match ownedHeapBufValidInMem m mu (.int w s) p cap len with
        | .error k => .error k
        | .ok () => .ok vis' := rfl

/-- A buffer that may be written may also be read. -/
theorem recEnterBuf_shared {m : MemoryState}
    {hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    {vis vis' : List AllocId} {w : IntWidth} {s : Bool} {p : PtrVal}
    {cap len : UInt64}
    (h : recEnterBufV2 m true hr vis (.int w s) p cap len = .ok vis') :
    recEnterBufV2 m false hr vis (.int w s) p cap len = .ok vis' := by
  rw [recEnterBuf_int_eq] at h
  rw [recEnterBuf_int_eq]
  cases hv : enterVis vis p with
  | none => rw [hv] at h; injection h
  | some vis1 =>
    rw [hv] at h
    dsimp only at h
    dsimp only
    cases hb : ownedHeapBufValidInMem m true (.int w s) p cap len with
    | error k => rw [hb] at h; injection h
    | ok u =>
      rw [hb] at h
      rw [ownedBuf_of_bufOk s (bufOk_of_ownedBuf hb).shared]
      exact h

end Anneal.AutoV2
