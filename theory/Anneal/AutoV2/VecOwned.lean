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
public import Anneal.MirWp.Reflection
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Buffer
public import Anneal.AutoV2.Owned
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.CellRef
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Scalar
public import Anneal.AutoV2.CoreScalar
public import Anneal.AutoV2.CoreVec

public section

/-!
# `Vec`s of structs and of `Vec`s (`Anneal.AutoV2.VecOwned`)

A `Vec` whose elements are not integers is one `Leaf.other`: the checker never
changes it. Its length can be read, and a shared reference to an element is
valid. The walk over the `Vec` visited the buffers that the element owns, so
they do not change either.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-! ## The elements of a buffer -/

theorem mul_aligned {n al : Nat} (h : alignedTo n al = true) (i : Nat) :
    alignedTo (i * n) al = true := by
  have h0 : Nat.mod n (Nat.pow 2 al) = 0 := nat_eq_of_beq h
  have h1 : Nat.mod (i * n) (Nat.pow 2 al) = 0 := by
    induction i with
    | zero =>
      rw [Nat.zero_mul]
      exact nat_zero_mod _
    | succ i ih =>
      rw [Nat.succ_mul]
      exact mod_add_of_mod_zero ih h0
  unfold alignedTo
  rw [h1]
  rfl

/-- Every element that `sliceElemsValidV2` checks decodes. -/
theorem sliceElems_decode {e : MirTy} {sz : Nat} :
    ∀ (n : Nat) (bs : List AllocByte), sliceElemsValidV2 e sz n bs = .ok () →
      ∀ i, i < n → ∃ v, decodeValV2 profileV2TargetEndian e
        ((bs.drop (i * sz)).take sz) = .ok (some v)
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, bs, h, i, hi => by
    unfold sliceElemsValidV2 at h
    induction hd : decodeValV2 profileV2TargetEndian e (bs.take sz) with
    | error k => rw [hd] at h; injection h
    | ok o =>
      rw [hd] at h
      induction o with
      | none => injection h
      | some v =>
        cases i with
        | zero =>
          refine ⟨v, ?_⟩
          rw [Nat.zero_mul]
          exact hd
        | succ i =>
          have h1 := sliceElems_decode n (bs.drop sz) h i
            (Nat.lt_of_succ_lt_succ hi)
          rw [drop_drop] at h1
          rw [Nat.succ_mul, Nat.add_comm]
          exact h1

/-- The walk over all elements visits element `i`. -/
theorem elems_walk {e : MirTy} {bytes : List AllocByte} {sz : Nat}
    {c : List AllocId → Val → Except FaultKind (List AllocId)}
    (hG : ∀ {v : Val} {vis r : List AllocId}, c vis v = .ok r →
      ∀ x, x ∈ vis → x ∈ r) :
    ∀ (n off : Nat) {vs : List Val} {vis r : List AllocId},
      decodeElemsV2 e bytes sz off n = .ok vs → recAllValsV2 c vis vs = .ok r →
      (∀ x, x ∈ vis → x ∈ r) ∧ ∀ i, i < n → ∃ v vis1 r1,
        decodeValV2 profileV2TargetEndian e
          ((bytes.drop (off + i * sz)).take sz) = .ok (some v) ∧
        c vis1 v = .ok r1 ∧ (∀ x, x ∈ vis → x ∈ vis1) ∧
        ∀ x, x ∈ r1 → x ∈ r
  | 0, _, vs, vis, r, h, hw => by
    injection h with h
    subst h
    injection hw with hw
    subst hw
    exact ⟨fun _ h => h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, off, vs, vis, r, h, hw => by
    unfold decodeElemsV2 at h
    induction hd : decodeValV2 profileV2TargetEndian e
        ((bytes.drop off).take sz) with
    | error k => rw [hd] at h; injection h
    | ok o =>
      rw [hd] at h
      induction o with
      | none => injection h
      | some v =>
        dsimp only at h
        induction hr : decodeElemsV2 e bytes sz (off + sz) n with
        | error k => rw [hr] at h; injection h
        | ok vs' =>
          rw [hr] at h
          injection h with h
          subst h
          unfold recAllValsV2 at hw
          induction hc : c vis v with
          | error k => rw [hc] at hw; injection hw
          | ok vis' =>
            rw [hc] at hw
            exact match elems_walk hG n (off + sz) hr hw with
            | ⟨h1, h2⟩ => by
              refine ⟨fun x hx => h1 x (hG hc x hx), fun i hi => ?_⟩
              cases i with
              | zero =>
                refine ⟨v, vis, vis', ?_, hc, fun _ h => h, h1⟩
                rw [Nat.zero_mul, Nat.add_zero]
                exact hd
              | succ i =>
                exact match h2 i (Nat.lt_of_succ_lt_succ hi) with
                | ⟨u, vis1, r1, h3, h4, h5, h6⟩ => by
                  refine ⟨u, vis1, r1, ?_, h4, fun x hx => h5 x (hG hc x hx),
                    h6⟩
                  rw [Nat.succ_mul, Nat.add_comm (i * sz), ← Nat.add_assoc]
                  exact h3

/-- What the check of a buffer says about element `i`. -/
theorem ownedBuf_elem {m : MemoryState} {mu : Bool} {e : MirTy} {p : PtrVal}
    {cap len : UInt64} {lay : LayoutData}
    (h : ownedHeapBufValidInMem m mu e p cap len = .ok ())
    (hLay : layoutOfTyV2 e = some lay) (hPos : 0 < lay.size)
    (hInt : isIntMirTy e = false) {i : Nat} (hi : i < len.toNat) :
    p.width = .isize ∧ ∃ b a, p.allocId = some b ∧ look m b = some a ∧
      a.live = true ∧ p.offsetBytes.toNat = 0 ∧
      len.toNat * lay.size ≤ a.bytes.length ∧ a.bytes.length < isizeMaxBytes ∧
      a.alignLog2 = lay.alignLog2 ∧
      ∃ v, decodeValV2 profileV2TargetEndian e
        ((a.bytes.drop (i * lay.size)).take lay.size) = .ok (some v) := by
  have hSz : Nat.beq lay.size 0 = false := by
    induction h0 : Nat.beq lay.size 0 with
    | false => rfl
    | true =>
      rw [nat_eq_of_beq h0] at hPos
      exact absurd hPos (Nat.lt_irrefl _)
  unfold ownedHeapBufValidInMem at h
  induction hh : heapBufValidInMem m mu e p cap len with
  | error k => rw [hh] at h; injection h
  | ok u =>
    rw [hh, hLay] at h
    dsimp only at h
    unfold heapBufValidInMem at hh
    induction h1 : IntWidth.beq p.width .isize with
    | false => rw [h1] at hh; injection hh
    | true =>
      rw [h1, hLay] at hh
      dsimp only at hh
      rw [hSz] at hh h
      induction h2 : Nat.ble len.toNat cap.toNat with
      | false => rw [h2] at hh; injection hh
      | true =>
        rw [h2] at hh
        have hLe : len.toNat ≤ cap.toNat := (nat_ble_iff _ _).mp h2
        induction h3 : Nat.blt (cap.toNat * lay.size) isizeMaxBytes with
        | false => rw [h3] at hh; injection hh
        | true =>
          rw [h3] at hh
          have hCap : Nat.beq cap.toNat 0 = false := by
            induction h0 : Nat.beq cap.toNat 0 with
            | false => rfl
            | true =>
              rw [nat_eq_of_beq h0] at hLe
              exact absurd (Nat.lt_of_lt_of_le hi hLe) (Nat.not_lt_zero _)
          rw [hCap] at hh h
          refine ⟨intWidth_eq_of_beq h1, ?_⟩
          induction h5 : p.allocId with
          | none => rw [h5] at hh; injection hh
          | some b =>
            rw [h5] at hh h
            dsimp only at hh h
            induction h6 : findAllocation b m.allocations with
            | none => rw [h6] at hh; injection hh
            | some a =>
              rw [h6] at hh h
              dsimp only at hh h
              induction h7 : Nat.beq p.offsetBytes.toNat 0 with
              | false => rw [h7] at h; injection h
              | true =>
                rw [h7] at h
                induction h8 : Nat.beq a.bytes.length (cap.toNat * lay.size) with
                | false => rw [h8] at h; injection h
                | true =>
                  rw [h8] at h
                  induction h9 : Nat.beq a.alignLog2 lay.alignLog2 with
                  | false => rw [h9] at h; injection h
                  | true =>
                    have hOff := nat_eq_of_beq h7
                    have hLen := nat_eq_of_beq h8
                    have hEnd : len.toNat * lay.size ≤ a.bytes.length := by
                      rw [hLen]
                      exact Nat.mul_le_mul_right _ hLe
                    rw [hOff, hInt] at hh
                    induction h10 : a.live with
                    | false => rw [h10] at hh; injection hh
                    | true =>
                      refine ⟨b, a, rfl, h6, h10, hOff, hEnd, ?_,
                        nat_eq_of_beq h9, ?_⟩
                      · rw [hLen]
                        exact (nat_blt_iff _ _).mp h3
                      · have hS : sliceElemsValidV2 e lay.size len.toNat
                            ((a.bytes.drop 0).take (len.toNat * lay.size)) =
                              .ok () := by
                          revert hh
                          induction (!a.live || !isInBounds a 0
                              (cap.toNat * lay.size) ||
                              !isAligned a 0 lay.alignLog2) with
                          | true => intro hh; injection hh
                          | false =>
                            induction (mu && !Mutability.beq a.mutability .mut) with
                            | true => intro hh; injection hh
                            | false => exact id
                        exact match sliceElems_decode _ _ hS i hi with
                        | ⟨v, hv⟩ => by
                          refine ⟨v, ?_⟩
                          rw [window_window a.bytes (mul_add_le_mul hi),
                            Nat.zero_add] at hv
                          exact hv

/-! ## A `Vec` behind a valid reference -/

theorem layoutOf_vec (e : MirTy) :
    layoutOfTyV2 (.vec e) = some ⟨24, 3⟩ := rfl

theorem decode_vec_any (e : MirTy) (bs : List AllocByte) :
    decodeValV2 profileV2TargetEndian (.vec e) bs =
      if !Nat.beq bs.length 24 then .error .unsupported
      else .ok (decodeVecHandleV2 .little bs) := rfl

theorem leavesOf_vec {e : MirTy} (he : isIntMirTy e = false) :
    leavesOf 0 (.vec e) = some [(0, .other (.vec e) 24 3)] := by
  cases e with
  | int w s => injection he
  | _ => rfl

theorem ownWalk_vec (m : MemoryState) (mu : Bool) (e : MirTy) (p : PtrVal)
    (cap len : UInt64) (vis : List AllocId) :
    ownWalk m mu (.vec e) (.vec p cap len) vis =
      match recResolveV2 none e with
      | none => .error .unsupported
      | some t =>
        if !Nat.blt cap.toNat isizeMaxBytes then .error .undefined
        else recEnterBufV2 m mu (elemWalk m mu) vis t p cap len := rfl

theorem recResolve_none {e t : MirTy} (h : recResolveV2 none e = some t) :
    t = e := by
  unfold recResolveV2 at h
  dsimp only at h
  induction h1 : recTyWfV2 none e with
  | false => rw [h1] at h; injection h
  | true =>
    rw [h1] at h
    injection h with h
    exact h.symm

/-- The handle of a `Vec` that the checker never changes. -/
structure OwnedVec (B m : MemoryState) (W : WriteSet) (mu : Bool) (e : MirTy)
    (aid : AllocId) (off : Nat) (bp : PtrVal) (cap len : UInt64) : Prop where
  /-- The handle loads from the current memory. -/
  load : loadIndirectV2 m (.vec e) ⟨aid, off⟩ = .ok (some (.vec bp cap len))
  /-- The capacity is addressable. -/
  small : Nat.blt cap.toNat isizeMaxBytes = true
  /-- The buffer is valid in the snapshot. -/
  buf : ownedHeapBufValidInMem B mu e bp cap len = .ok ()
  /-- The walk over the elements, and what it visits. -/
  walk : ∃ vis r, enterVis [] bp = some vis ∧
    walkBuf B mu (elemWalk B mu) e bp cap len vis = .ok r ∧
    ∀ b, b ∈ r → ∀ i, ¬ W b i

theorem PointsTo.ownedVec {B m : MemoryState} {W : WriteSet} {mu : Bool}
    {e : MirTy} {aid : AllocId} {off : Nat} (he : isIntMirTy e = false)
    (h : PointsTo B W mu (.vec e) aid off) (hExt : MemExt W B m) :
    ∃ bp cap len, OwnedVec B m W mu e aid off bp cap len := by
  exact match h with
  | ⟨a, lay, ls, vis, hp, ha, hl, _, hal, hb, _, _, hAcc⟩ => by
    have hInv := pointeeLeaves_inv hp
    have hLay := hInv.1
    have hLs := hInv.2.1
    rw [layoutOf_vec] at hLay
    injection hLay with hLay
    subst hLay
    rw [leavesOf_vec he] at hLs
    injection hLs with hLs
    subst hLs
    have hA := hAcc _ (.head _)
    exact match hA.2 with
    | ⟨v, r, hv, hw, hNo⟩ => by
      have hLen : (((a.bytes.drop off).drop 0).take 24).length = 24 :=
        length_window a.bytes hb
      have hDec := hv
      rw [decode_vec_any, hLen] at hDec
      injection hDec with hDec
      exact match decodeVecHandle_inv hDec with
      | ⟨bp, cap, len, hv', _, hc⟩ => by
        subst hv'
        rw [ownWalk_vec] at hw
        induction hr : recResolveV2 none e with
        | none => rw [hr] at hw; injection hw
        | some t =>
          rw [hr] at hw
          have ht := recResolve_none hr
          subst ht
          dsimp only at hw
          rw [hc] at hw
          change recEnterBufV2 B mu (elemWalk B mu) [] t bp cap len = _ at hw
          rw [recEnterBuf_eq] at hw
          induction hn : enterVis [] bp with
          | none => rw [hn] at hw; injection hw
          | some vis' =>
            rw [hn] at hw
            dsimp only at hw
            refine ⟨bp, cap, len, ?_, hc, ?_, vis', r, hn, hw, hNo⟩
            · exact match hExt.keep aid a ha with
              | ⟨b, hb', hEv⟩ => by
                have hWin : (b.bytes.drop off).take 24 =
                    ((a.bytes.drop off).drop 0).take 24 :=
                  hEv.window off 0 24 hA.1
                unfold loadIndirectV2
                rw [layoutOf_vec]
                dsimp only
                rw [readBytes_ok hb' (hEv.live.trans hl)
                  (by rw [isAligned_congr hEv.align]; exact hal)
                  (by rw [hEv.len]; exact hb)]
                dsimp only
                rw [hWin]
                exact hv
            · unfold walkBuf at hw
              induction ho : ownedHeapBufValidInMem B mu t bp cap len with
              | error k => rw [ho] at hw; injection hw
              | ok u => rfl

section
variable {B m : MemoryState} {W : WriteSet} {mu : Bool} {e : MirTy}
  {aid : AllocId} {o : UInt64} {bp : PtrVal} {cap len : UInt64}

/-- The walk over the `Vec` does not write the buffer. -/
theorem OwnedVec.same (hv : OwnedVec B m W mu e aid o.toNat bp cap len)
    (hExt : MemExt W B m) : ∀ b, bp.allocId = some b → SameAt B m b := by
  intro b hb
  exact match hv.walk with
  | ⟨vis, r, hn, hw, hNo⟩ => by
    refine hExt.same (hNo b ?_)
    refine (walkBuf_follows (S := fun _ => True) (m := B) (m' := B) (mu := mu)
      (mu' := mu) (hr' := elemWalk B mu) id
      (fun v => validAt_follows (fun _ _ _ h => h) id (Nat.le_refl _) e v
        (.inl rfl))
      (p := bp) (fun _ _ _ h => h) cap len).grows hw b ?_
    unfold enterVis at hn
    rw [hb] at hn
    injection hn with hn
    subst hn
    exact .head _

/-- The semantics reads the same handle. -/
theorem OwnedVec.read (hv : OwnedVec B m W mu e aid o.toNat bp cap len)
    (h : PointsTo B W mu (.vec e) aid o.toNat) (hExt : MemExt W B m)
    (hOwned : isOwnedDataTyV2 e = true) :
    readVecFromRef m false e ⟨some aid, o, .isize⟩ =
      .ok ⟨e, bp, cap, len⟩ := by
  have hR : refValidInMem m .shared (.vec e) (.ptr ⟨some aid, o, .isize⟩) =
      .ok () := PointsTo.refValid (rm := .shared) .isize (h.ext hExt).shared
  have hBuf : ownedHeapBufValidInMem m false e bp cap len = .ok () :=
    ownedBuf_same (fun h => by injection h) (hv.same hExt) hv.buf
  have hElem : isVectorElementV2 e = true := by
    unfold isVectorElementV2
    rw [hOwned]
    rfl
  unfold readVecFromRef
  rw [hElem]
  change (match refValidInMem m .shared (.vec e)
      (.ptr ⟨some aid, o, .isize⟩) with
    | .error k => Except.error k
    | .ok () => _) = _
  rw [hR]
  dsimp only
  rw [hv.load]
  dsimp only
  unfold vecRefValidInMem vecBufferValidInMem
  dsimp only
  rw [hElem, hv.small, hBuf]
  rfl

/-- A value with these leaves owns no memory. -/
@[expose] def plainLeaves : List (Nat × Leaf) → Bool
  | [] => true
  | (_, .ints _ _) :: ls => plainLeaves ls
  | (_, .vec _ _) :: _ => false
  | (_, .other ty _ _) :: ls => isFlagTy ty && plainLeaves ls

theorem bufWalk_plain (m : MemoryState) (mu : Bool) (bs : List AllocByte)
    (vis : List AllocId) : ∀ {ls : List (Nat × Leaf)}, plainLeaves ls = true →
      (∀ p, p ∈ ls → LeafBytes bs p) → bufWalk m mu bs vis ls = .ok vis
  | [], _, _ => rfl
  | (_, .ints _ _) :: ls, h, hB =>
    bufWalk_plain m mu bs vis (ls := ls) h (fun p hp => hB p (.tail _ hp))
  | (_, .vec _ _) :: _, h, _ => by injection h
  | (d, .other ty n al) :: ls, h, hB => by
    have h1 : (isFlagTy ty && plainLeaves ls) = true := h
    exact match hB _ (.head _) with
    | ⟨_, v, hv⟩ => by
      have hW : ownWalk m mu ty v vis = .ok vis := by
        cases ty with
        | bool => cases v <;> rfl
        | char => cases v <;> rfl
        | _ => injection bool_and_left h1
      rw [bufWalk_other, hv]
      dsimp only
      rw [hW]
      exact bufWalk_plain m mu bs vis (bool_and_right h1)
        (fun p hp => hB p (.tail _ hp))

/-- An element of the buffer. -/
theorem OwnedVec.elem (hv : OwnedVec B m W mu e aid o.toNat bp cap len)
    (hExt : MemExt W B m) (he : isIntMirTy e = false) {lay : LayoutData}
    {ls : List (Nat × Leaf)} (hp : pointeeLeaves e = some (lay, ls))
    (hAl : alignedTo lay.size lay.alignLog2 = true)
    (hWk : (tyHasHeapHandleV2 e || plainLeaves ls) = true) {i : Nat}
    (hi : i < len.toNat) :
    ∃ b oo, ptrAdvanceElem m lay.size bp i = .ok ⟨some b, oo, .isize⟩ ∧
      PointsTo B W false e b oo.toNat := by
  have hInv := pointeeLeaves_inv hp
  have hPos := hInv.2.2.1
  exact match ownedBuf_elem hv.buf hInv.1 hPos he hi with
  | ⟨hw, b, a, hb, ha, hl, h0, hLen, hSm, hAlign, v, hd⟩ => by
    have hEnd : i * lay.size + lay.size ≤ a.bytes.length :=
      Nat.le_trans (mul_add_le_mul hi) hLen
    have hIn' : 0 + lay.size ≤ (a.bytes.drop (i * lay.size)).length := by
      rw [Nat.zero_add, length_drop]
      exact le_sub_of_add_le hEnd
    have hLeaves := decode_leaves B false (a.bytes.drop (i * lay.size)) e 0 ls
      lay v hInv.2.1 hInv.1 hIn' hd
    have hNo : (∀ j, ¬ W b j) ∧ ∃ r : List AllocId,
        (∀ x, x ∈ r → ∀ j, ¬ W x j) ∧
        ∃ vis1, bufWalk B false (a.bytes.drop (i * lay.size)) [b] ls =
          .ok vis1 ∧ ∀ x, x ∈ vis1 → x ∈ r := by
      exact match hv.walk with
      | ⟨vis, r, hn, hwalk, hNo⟩ => by
        have hVis : vis = [b] := by
          unfold enterVis at hn
          rw [hb] at hn
          injection hn with hn
          exact hn.symm
        subst hVis
        have hF : ∀ u, Follows (fun _ => True)
            (fun vis => elemWalk B mu vis e u)
            (fun vis => elemWalk B mu vis e u) := fun u =>
          validAt_follows (fun _ _ _ h => h) id (Nat.le_refl _) e u (.inl rfl)
        have hIn : b ∈ r :=
          (walkBuf_follows (S := fun _ => True) (m := B) (m' := B) (mu := mu)
            (mu' := mu) (hr' := elemWalk B mu) id hF (p := bp)
            (fun _ _ _ h => h) cap len).grows hwalk b (.head _)
        refine ⟨hNo b hIn, r, hNo, ?_⟩
        induction hh : tyHasHeapHandleV2 e with
        | false =>
          rw [hh] at hWk
          refine ⟨[b], bufWalk_plain B false _ [b] hWk hLeaves.1,
            fun x hx => ?_⟩
          cases hx with
          | head => exact hIn
          | tail _ h => cases h
        | true =>
          unfold walkBuf at hwalk
          rw [hv.buf, hh] at hwalk
          dsimp only at hwalk
          unfold heapElemsOfV2 at hwalk
          rw [hInv.1, hb] at hwalk
          dsimp only at hwalk
          rw [show findAllocation b B.allocations = some a from ha, h0]
            at hwalk
          change (match decodeElemsV2 e a.bytes lay.size 0 len.toNat with
            | .error k => Except.error k
            | .ok vs => recAllValsV2 (fun vis' v => elemWalk B mu vis' e v)
              [b] vs) = .ok r at hwalk
          induction hds : decodeElemsV2 e a.bytes lay.size 0 len.toNat with
          | error k => rw [hds] at hwalk; injection hwalk
          | ok vs =>
            rw [hds] at hwalk
            exact match (elems_walk (c := fun vis' v => elemWalk B mu vis' e v)
                (fun hc => (hF _).grows hc) _ _ hds hwalk).2 i hi with
            | ⟨u, vis1, r1, hu, hc, hSub, hR1⟩ => by
              rw [Nat.zero_add, hd] at hu
              injection hu with hu
              injection hu with hu
              subst hu
              exact match (validAt_follows (S := fun _ => True) (m := B)
                  (m' := B) (mu := mu) (mu' := false) (fun _ _ _ h => h)
                  (fun h => by injection h) (n := B.allocations.length + 1)
                  (n' := B.allocations.length + 2) (Nat.le_succ _) e v
                  (.inl rfl)).run hc
                  hSub (fun _ _ => .inr True.intro) with
              | ⟨r0, h1, hR⟩ => by
                refine ⟨r0, ?_, fun x hx => hR1 x (hR.sub x hx)⟩
                rw [← hLeaves.2 [b]]
                exact h1
    exact match hNo, hExt.keep b a ha with
    | ⟨hNoB, r, hNo, vis1, hWalk, hSub⟩, ⟨a', ha', hEv⟩ => by
      have hIn : i * lay.size ≤ a.bytes.length :=
        Nat.le_trans (Nat.le_add_right _ _) hEnd
      have hDelta : i * lay.size < isizeMaxBytes := Nat.lt_of_le_of_lt hIn hSm
      have hTo : (UInt64.ofNat (0 + i * lay.size)).toNat = i * lay.size := by
        rw [Nat.zero_add]
        exact toNat_uint64_ofNat_lt (Nat.lt_trans hDelta (by decide))
      have hSz : Nat.beq lay.size 0 = false := by
        induction h1 : Nat.beq lay.size 0 with
        | false => rfl
        | true =>
          rw [nat_eq_of_beq h1] at hPos
          exact absurd hPos (Nat.lt_irrefl _)
      refine ⟨b, UInt64.ofNat (0 + i * lay.size), ?_, ?_⟩
      · unfold ptrAdvanceElem ptrAddInMem
        rw [hSz, hb]
        dsimp only
        rw [nat_blt_true hDelta]
        rw [show findAllocation b m.allocations = some a' from ha']
        dsimp only
        rw [hEv.live, hl, hEv.len, h0, Nat.zero_add, nat_ble_true hIn]
        exact match bp, hb, hw with
        | ⟨_, oo, ww⟩, hb, hw => by
          dsimp only at hb hw
          subst hb
          subst hw
          rfl
      · rw [hTo]
        refine ⟨a, lay, ls, vis1, hp, ha, hl, (fun h => by cases h), ?_, hEnd,
          hLeaves.1, hWalk, fun q hq => ?_⟩
        · have h1 := isAligned_add (d := i * lay.size) (isAligned_zero hAlign)
            (Nat.le_refl _) (mul_aligned hAl i)
          rw [Nat.zero_add] at h1
          exact h1
        · exact match q, hq with
          | (_, .ints _ _), _ => by exact fun h => by injection h
          | (_, .vec _ _), _ => by
            exact ⟨fun _ _ => hNoB _, fun h => by injection h⟩
          | (d, .other ty n al), hq => by
            exact match bufWalk_frozen hWalk hq with
            | ⟨u, r0, h1, h2, h3⟩ => by
              exact ⟨fun _ _ => hNoB _, u, r0, h1, h2,
                fun x hx => hNo x (hSub x (h3 x hx).2)⟩

end

/-! ## Calls -/

/-- A reference to a `Vec` whose elements are not integers. -/
@[expose] noncomputable def asOwnedVecRef (ty : MirTy) :
    Option (Mutability × MirTy) :=
  match ty with
  | .ref mu (.vec e) =>
    if !isIntMirTy e && isOwnedDataTyV2 e then some (mu, e) else none
  | _ => none

theorem asOwnedVecRef_eq {ty e : MirTy} {mu : Mutability}
    (h : asOwnedVecRef ty = some (mu, e)) :
    ty = .ref mu (.vec e) ∧ isIntMirTy e = false ∧
      isOwnedDataTyV2 e = true := by
  unfold asOwnedVecRef at h
  cases ty with
  | ref mu' pt =>
    cases pt with
    | vec e' =>
      dsimp only at h
      induction hg : (!isIntMirTy e' && isOwnedDataTyV2 e') with
      | false => rw [hg] at h; injection h
      | true =>
        rw [hg] at h
        injection h with h
        injection h with h1 h2
        subst h1
        subst h2
        exact ⟨rfl, bool_not_true_eq_false (bool_and_left hg),
          bool_and_right hg⟩
    | _ => injection h
  | _ => injection h

/-- Transfer of `Vec::len`. -/
@[expose] noncomputable def absOwnedLen (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    match asOwnedVecRef t1 with
    | some _ =>
      if a1.isAny && isUsize dstTy then some ⟨.any, st, false⟩ else none
    | none => none
  | _ => none

/-- Transfer of `Vec::index`. -/
@[expose] noncomputable def absOwnedIndex (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1), (t2, _)] =>
    match asOwnedVecRef t1 with
    | some (_, e) =>
      match pointeeLeaves e with
      | some (lay, ls) =>
        if a1.isAny && isUsize t2 && MirTy.beq dstTy (.ref .shared e) &&
            alignedTo lay.size lay.alignLog2 &&
            (tyHasHeapHandleV2 e || plainLeaves ls) then
          some ⟨.any, st, true⟩
        else none
      | none => none
    | none => none
  | _ => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- `absOwnedLen` is sound. -/
theorem absOwnedLen_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes} (ha : absOwnedLen st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .vecLen vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absOwnedLen at ha
      dsimp only at ha
      induction ht : asOwnedVecRef t1 with
      | none => rw [ht] at ha; injection ha
      | some q =>
        exact match q, ht with
        | (mu, e), ht => by
          rw [ht] at ha
          dsimp only at ha
          induction hg : (a1.isAny && isUsize dstTy) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            exact match asOwnedVecRef_eq ht with
            | ⟨e1, he, hOwned⟩ => by
              have e2 := isUsize_eq (bool_and_right hg)
              subst e1
              subst e2
              have hAny := isAny_eq (bool_and_left hg)
              subst hAny
              exact match ValOk.vec_ptr h1 with
              | ⟨aid, o, hv1, hp⟩ => by
                subst hv1
                exact match hp.ownedVec he h.ext with
                | ⟨bp, cap, len, hv⟩ => by
                  have hR := hv.read hp h.ext hOwned
                  refine .inr ⟨usizeScalarVal len.toNat, m, ?_, h,
                    valOk_of_copyData B W rfl (check_trunc .isize false _)⟩
                  change CoreCallOutcome.ofExcept
                    (match evalVecLen m e ⟨some aid, o, .isize⟩ with
                    | .error k => .error k
                    | .ok v => .ok (v, m)) = _
                  unfold evalVecLen
                  rw [hR]
                  rfl

theorem ownedIndex_exec (body : Body) {mu : Mutability} (e : MirTy)
    (p : PtrVal) (sv : ScalarVal) :
    coreExec body m .vecIndex
        [(.ref mu (.vec e), .ptr p), (.int .isize false, .scalar sv)]
        (.ref .shared e) =
      evalVecIndexOutcome m .shared e p (UInt64.ofNat sv.bits.toNat) := by
  have hE : ∀ (b : Bool) (x : CoreCallOutcome) (y : CoreCallOutcome),
      b = true → (match (if !b then
          some (CoreCallOutcome.fault .unsupported) else some x) with
        | some res => res
        | none => y) = x := by
    intro b x y hb
    subst hb
    rfl
  exact hE _ _ _ (mirTy_beq_refl _)

/-- `absOwnedIndex` is sound. -/
theorem absOwnedIndex_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes} (ha : absOwnedIndex st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .vecIndex vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | [_], ha, _ => by injection ha
  | _ :: _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1), (t2, a2)], ha, hArgs => by
    exact match hArgs.two with
    | ⟨v1, v2, hvs, h1, h2⟩ => by
      subst hvs
      unfold absOwnedIndex at ha
      dsimp only at ha
      induction ht : asOwnedVecRef t1 with
      | none => rw [ht] at ha; injection ha
      | some q =>
        exact match q, ht with
        | (mu, e), ht => by
          rw [ht] at ha
          dsimp only at ha
          induction hp : pointeeLeaves e with
          | none => rw [hp] at ha; injection ha
          | some q =>
            exact match q, hp with
            | (lay, fs), hp => by
              rw [hp] at ha
              dsimp only at ha
              induction hg : (a1.isAny && isUsize t2 &&
                  MirTy.beq dstTy (.ref .shared e) &&
                  alignedTo lay.size lay.alignLog2 &&
                  (tyHasHeapHandleV2 e || plainLeaves fs)) with
              | false => rw [hg] at ha; injection ha
              | true =>
                rw [hg] at ha
                injection ha with ha
                subst ha
                have g4 := bool_and_left hg
                have g3 := bool_and_left g4
                have g2 := bool_and_left g3
                exact match asOwnedVecRef_eq ht with
                | ⟨e1, he, hOwned⟩ => by
                  have e2 := isUsize_eq (bool_and_right g2)
                  have e3 := mirTy_beq_sound _ _ (bool_and_right g3)
                  subst e1
                  subst e2
                  subst e3
                  have hAny := isAny_eq (bool_and_left g2)
                  subst hAny
                  exact match ValOk.vec_ptr h1, int_check_inv h2.check with
                  | ⟨aid, o, hv1, hPt⟩, ⟨b2, hv2, _⟩ => by
                    subst hv1
                    subst hv2
                    exact match hPt.ownedVec he h.ext with
                    | ⟨bp, cap, len, hv⟩ => by
                      have hR := hv.read hPt h.ext hOwned
                      have hE := ownedIndex_exec (m := m) (mu := mu) body e
                        ⟨some aid, o, .isize⟩ ⟨.isize, false, b2⟩
                      have hO : evalVecIndexOutcome m .shared e
                          ⟨some aid, o, .isize⟩ (UInt64.ofNat b2.toNat) =
                          (if !Nat.blt (UInt64.ofNat b2.toNat).toNat
                              len.toNat then .panicked
                          else match ptrAdvanceElem m lay.size bp
                              (UInt64.ofNat b2.toNat).toNat with
                            | .error k => .fault k
                            | .ok elemPtr =>
                              match refValidInMem m .shared e
                                  (.ptr elemPtr) with
                              | .error k => .fault k
                              | .ok () => .ok (.ptr elemPtr) m) := by
                        unfold evalVecIndexOutcome
                        dsimp only
                        rw [show Mutability.beq .shared .mut = false from rfl,
                          hR, (pointeeLeaves_inv hp).1]
                        rfl
                      induction hi : Nat.blt (UInt64.ofNat b2.toNat).toNat
                          len.toNat with
                      | false =>
                        refine .inl ⟨rfl, hE.trans ?_⟩
                        rw [hO, hi]
                        rfl
                      | true =>
                        exact match hv.elem h.ext he hp (bool_and_right g4)
                            (bool_and_right hg) ((nat_blt_iff _ _).mp hi) with
                        | ⟨b, oo, hAdv, hPe⟩ => by
                          refine .inr ⟨_, m, hE.trans ?_, h,
                            ValOk.thin hPe⟩
                          rw [hO, hi, hAdv]
                          dsimp only
                          rw [PointsTo.refValid (rm := .shared) .isize
                            (hPe.ext h.ext)]
                          rfl

end

end Anneal.AutoV2
