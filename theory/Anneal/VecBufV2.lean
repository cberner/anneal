-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.VecFrameV2
public import Anneal.MirWp.V2Memory
public import Anneal.MirWp.LeBytesBridge
public import Anneal.Stdlib.Mem

public section

namespace Anneal.VecBufV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.VecFrameV2
open Anneal.CallSummaryV2 Anneal.LoopInvV2
open Anneal.MirWp.V2Memory.Internal

/-!
# Buffers of Integers in Profile v2 Memory (`Anneal.VecBufV2`)

A contract for a `Vec` operation reads a handle through a reference, reads and
writes elements of its buffer, may move the buffer to a larger allocation, and
writes the handle back. Each step faults when the reference, the buffer, or the
range of elements is invalid. For elements of integer type, this module proves
that the steps succeed when the reference is valid and the range is in bounds.

- `AccV2 m isMut aid off size al a`: the bytes `off .. off + size` of the
  allocation `a` can be read, and written if `isMut`.
- `IntBufV2 m isMut w p cap len`: `p` is a buffer of `len` integers with
  capacity `cap`. This is the same as `ownedHeapBufValidInMem`
  (`intBuf_of_valid`, `valid_of_intBuf`), in a form to do case analysis on.
  `IntBufV2.readElems`, `IntBufV2.readElem`, and `IntBufV2.writeElems` access
  its elements, and `ensure_int` grows it.
- `VecAtV2 m isMut w s p vm aid a`: the pointer `p` refers to a `Vec` whose
  handle is `vm`. A valid reference gives one (`vecAt_of_refValid`) and one
  gives a valid reference (`VecAtV2.refValid`). `VecAtV2.read` reads the
  handle, and `VecAtV2.store` replaces it and gives the `VecAtV2` of the new
  handle.
-/

theorem not_false_true {b : Bool} (h : (!b) = false) : b = true := by
  cases b with
  | true => rfl
  | false => cases h

/-- A successful result behind an error guard: the guard is off. -/
theorem of_err_ite {α : Type} {c : Bool} {k : FaultKind}
    {rest : Except FaultKind α} {v : α}
    (h : (if c = true then Except.error k else rest) = Except.ok v) :
    c = false ∧ rest = Except.ok v := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

/-- Take the `else` branch of the outermost conditional of the goal. -/
theorem stepF {α : Type} {c : Bool} {a b r : α} (h : c = false) (k : b = r) :
    (if c = true then a else b) = r := by
  rw [h]; exact k

/-- Take the `then` branch of the outermost conditional of the goal. -/
theorem stepT {α : Type} {c : Bool} {a b r : α} (h : c = true) (k : a = r) :
    (if c = true then a else b) = r := by
  rw [h]; exact k

theorem ble_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq_true_of_le h

theorem layout_int (w : IntWidth) (s : Bool) :
    layoutOfTyV2 (.int w s) = some (intLayout w) := by
  cases w <;> rfl

theorem intSize (w : IntWidth) : (intLayout w).size = w.byteSize := by
  cases w <;> rfl

theorem intSize_pos (w : IntWidth) : 0 < w.byteSize := by
  cases w <;> decide

theorem intSize_beq (w : IntWidth) : Nat.beq (intLayout w).size 0 = false := by
  cases w <;> rfl

/-- Initialized bytes of the size of an integer decode to an integer. -/
theorem decode_int {w : IntWidth} {s : Bool} {bs : List AllocByte}
    (hLen : bs.length = w.byteSize) (hInit : isSliceAllInit bs = true) :
    ∃ bits : BitVec 128,
      decodeValV2 profileV2TargetEndian (.int w s) bs =
        .ok (some (.scalar ⟨w, s, bits⟩)) ∧
      checkValV2 (.scalar ⟨w, s, bits⟩) (.int w s) = true := by
  let ⟨raw, hRaw, _⟩ :=
    Anneal.Stdlib.Mem.initBytes?_some_of_isSliceAllInit hInit
  let ⟨hDec, hChk⟩ :=
    Anneal.MirWp.LeBytesBridge.decodeVal_int_of_initBytes?
      profileV2TargetEndian w s hLen hRaw
  exact ⟨_, hDec, hChk⟩

/-! ## Accessible bytes -/

/-- `a` is the allocation `aid` of `m`. It is live, holds `size` bytes at
offset `off`, which is aligned to `2 ^ al`, and is mutable if `isMut`. -/
structure AccV2 (m : MemoryState) (isMut : Bool) (aid : AllocId)
    (off size al : Nat) (a : Allocation) : Prop where
  find : findAllocation aid m.allocations = some a
  live : a.live = true
  mutOk : isMut = true → a.mutability = .mut
  bounds : off + size ≤ a.bytes.length
  aligned : isAligned a off al = true

theorem AccV2.read {m : MemoryState} {isMut : Bool} {aid : AllocId}
    {off size al : Nat} {a : Allocation} (h : AccV2 m isMut aid off size al a) :
    readBytes m ⟨aid, off⟩ size al = .ok ((a.bytes.drop off).take size) :=
  readBytes_ok_of_alloc (place := ⟨aid, off⟩) h.find h.live
    (ble_of_le h.bounds) h.aligned

theorem AccV2.write {m : MemoryState} {aid : AllocId} {off size al : Nat}
    {a : Allocation} (h : AccV2 m true aid off size al a)
    {bs : List AllocByte} (hLen : bs.length = size) :
    ∃ m', writeBytes m ⟨aid, off⟩ al bs = .ok m' := by
  have hW := writeBytes_ok_of_alloc (place := ⟨aid, off⟩) (bytes := bs)
    h.find h.live (h.mutOk rfl) (ble_of_le (by rw [hLen]; exact h.bounds))
    h.aligned
  cases hZ : Nat.beq bs.length 0 with
  | true => exact ⟨m, by rw [hW, hZ]; rfl⟩
  | false => exact ⟨_, by rw [hW, hZ]; rfl⟩

theorem AccV2.frame {m m' : MemoryState} {isMut : Bool} {aid : AllocId}
    {off size al : Nat} {a : Allocation} (h : AccV2 m isMut aid off size al a)
    (hS : SameAt m m' aid) : AccV2 m' isMut aid off size al a :=
  ⟨hS.trans h.find, h.live, h.mutOk, h.bounds, h.aligned⟩

theorem AccV2.shrink {m : MemoryState} {isMut : Bool} {aid : AllocId}
    {off size size' al : Nat} {a : Allocation}
    (h : AccV2 m isMut aid off size al a) (hLe : size' ≤ size) :
    AccV2 m isMut aid off size' al a :=
  ⟨h.find, h.live, h.mutOk,
    Nat.le_trans (Nat.add_le_add_left hLe off) h.bounds, h.aligned⟩

theorem intAlign (w : IntWidth) :
    Nat.pow 2 (intLayout w).alignLog2 = w.byteSize := by
  cases w <;> rfl

theorem beq_zero_mul (i w : Nat) : Nat.beq (Nat.mod (i * w) w) 0 = true := by
  rw [show Nat.mod (i * w) w = 0 from Nat.mul_mod_left i w]
  rfl

/-- `count` elements starting at element `idx` of a buffer of `n` integers. -/
theorem AccV2.elems {m : MemoryState} {isMut : Bool} {aid : AllocId}
    {w : IntWidth} {n : Nat} {a : Allocation}
    (h : AccV2 m isMut aid 0 (n * w.byteSize) (intLayout w).alignLog2 a)
    {idx count : Nat} (hLe : idx + count ≤ n) :
    AccV2 m isMut aid (idx * w.byteSize) (count * w.byteSize)
      (intLayout w).alignLog2 a := by
  refine ⟨h.find, h.live, h.mutOk, ?_, ?_⟩
  · rw [← Nat.add_mul]
    have hB := h.bounds
    rw [Nat.zero_add] at hB
    exact Nat.le_trans (Nat.mul_le_mul_right _ hLe) hB
  · have hA := h.aligned
    unfold isAligned at hA
    unfold isAligned
    rw [Anneal.InitLemmas.bool_and_left hA, intAlign w, beq_zero_mul]
    rfl

/-! ## Buffers of integers -/

/-- The buffer of a `Vec` of `len` integers of width `w` with capacity `cap`:
either it is empty and `p` only has to be aligned, or it is a whole allocation
of `cap` elements whose first `len` elements are initialized. -/
inductive IntBufV2 (m : MemoryState) (isMut : Bool) (w : IntWidth)
    (p : PtrVal) (cap len : UInt64) : Prop where
  | empty (hCap : cap.toNat = 0) (hLen : len.toNat = 0)
      (hWidth : p.width = .isize)
      (hPtr : zeroCapPtrValidInMem m (intLayout w).alignLog2 p = .ok ()) :
      IntBufV2 m isMut w p cap len
  | alloc {aid : AllocId} {a : Allocation} (hCap : cap.toNat ≠ 0)
      (hLen : len.toNat ≤ cap.toNat) (hWidth : p.width = .isize)
      (hSize : cap.toNat * w.byteSize < isizeMaxBytes)
      (hId : p.allocId = some aid) (hOff : p.offsetBytes.toNat = 0)
      (hAcc : AccV2 m isMut aid 0 (cap.toNat * w.byteSize)
        (intLayout w).alignLog2 a)
      (hBytes : a.bytes.length = cap.toNat * w.byteSize)
      (hAlign : a.alignLog2 = (intLayout w).alignLog2)
      (hInit : isSliceAllInit (a.bytes.take (len.toNat * w.byteSize)) = true) :
      IntBufV2 m isMut w p cap len

theorem intWidth_eq {a b : IntWidth} (h : IntWidth.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem or_false_of {a b : Bool} (h : (a || b) = false) :
    a = false ∧ b = false := Anneal.InitLemmas.bool_or_eq_false h

theorem mut_eq {a : Mutability} (h : Mutability.beq a .mut = true) :
    a = .mut := by
  cases a <;> first | rfl | cases h

theorem isInt_int (w : IntWidth) (s : Bool) :
    isIntMirTy (.int w s) = true := rfl

theorem beq_ne {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := fun e => by
  rw [e, Anneal.InitLemmas.nat_beq_refl] at h
  cases h

/-- A valid integer buffer has the shape `IntBufV2`. -/
theorem intBuf_of_valid {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {s : Bool} {p : PtrVal} {cap len : UInt64}
    (h : ownedHeapBufValidInMem m isMut (.int w s) p cap len = .ok ()) :
    IntBufV2 m isMut w p cap len := by
  unfold ownedHeapBufValidInMem at h
  cases hH : heapBufValidInMem m isMut (.int w s) p cap len with
  | error k => rw [hH] at h; cases h
  | ok u =>
    rw [hH, layout_int] at h
    dsimp only at h
    rw [intSize_beq, Bool.false_or] at h
    unfold heapBufValidInMem at hH
    let ⟨hW, hH⟩ := of_err_ite hH
    rw [layout_int] at hH
    dsimp only at hH
    rw [intSize_beq] at hH
    let ⟨hLe, hH⟩ := of_err_ite hH
    let ⟨hSz, hH⟩ := of_err_ite hH
    rw [iteF false rfl] at hH
    have hWidth := intWidth_eq (not_false_true hW)
    have hLe' : len.toNat ≤ cap.toNat :=
      Nat.le_of_ble_eq_true (not_false_true hLe)
    have hSz' := Nat.le_of_ble_eq_true (not_false_true hSz)
    rw [intSize] at hSz' h hH
    cases hC : Nat.beq cap.toNat 0 with
    | true =>
      rw [hC, iteT true rfl] at hH
      have hC' := Nat.eq_of_beq_eq_true hC
      exact .empty hC' (Nat.eq_zero_of_le_zero (by rw [← hC']; exact hLe'))
        hWidth hH
    | false =>
      rw [hC, iteF false rfl] at hH h
      cases hP : p.allocId with
      | none => rw [hP] at hH; cases hH
      | some aid =>
        rw [hP] at hH h
        dsimp only at hH h
        cases hF : findAllocation aid m.allocations with
        | none => rw [hF] at hH; cases hH
        | some a =>
          rw [hF] at hH h
          dsimp only at hH h
          let ⟨hG, hH⟩ := of_err_ite hH
          let ⟨hM, hH⟩ := of_err_ite hH
          rw [isInt_int, iteT true rfl] at hH
          let ⟨hI, _⟩ := of_err_ite hH
          let ⟨hO, _⟩ := of_err_ite h
          let ⟨hG1, hAl⟩ := or_false_of hG
          let ⟨hLv, hBd⟩ := or_false_of hG1
          let ⟨hO1, hOAl⟩ := or_false_of hO
          let ⟨hOff, hBytes⟩ := or_false_of hO1
          have hOff' := Nat.eq_of_beq_eq_true (not_false_true hOff)
          have hI' := not_false_true hI
          rw [hOff'] at hI' hBd hAl
          refine .alloc (beq_ne hC) hLe' hWidth hSz' hP hOff'
            ⟨hF, not_false_true hLv, ?_,
              Nat.le_of_ble_eq_true (not_false_true hBd),
              not_false_true hAl⟩
            (Nat.eq_of_beq_eq_true (not_false_true hBytes))
            (Nat.eq_of_beq_eq_true (not_false_true hOAl)) hI'
          intro hMut
          rw [hMut] at hM
          exact mut_eq (not_false_true hM)

theorem not_true_false {b : Bool} (h : b = true) : (!b) = false := by
  rw [h]; rfl

theorem natBeq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Anneal.VecFrameV2.nat_beq_false_of_ne h

theorem widthBeq (w : IntWidth) : IntWidth.beq w w = true := by
  cases w <;> rfl

/-- An integer buffer of the shape `IntBufV2` is valid. -/
theorem valid_of_intBuf {m : MemoryState} {isMut : Bool} {w : IntWidth}
    (s : Bool) {p : PtrVal} {cap len : UInt64}
    (h : IntBufV2 m isMut w p cap len) :
    ownedHeapBufValidInMem m isMut (.int w s) p cap len = .ok () := by
  cases h with
  | empty hCap hLen hWidth hPtr =>
    have hH : heapBufValidInMem m isMut (.int w s) p cap len = .ok () := by
      unfold heapBufValidInMem
      rw [hWidth, layout_int]
      dsimp only
      rw [intSize_beq, hCap, hLen, Nat.zero_mul]
      exact stepF rfl (stepF rfl (stepF rfl (stepF rfl (stepT rfl hPtr))))
    unfold ownedHeapBufValidInMem
    rw [hH, layout_int]
    dsimp only
    rw [hCap]
    exact stepT (by cases Nat.beq (intLayout w).size 0 <;> rfl) rfl
  | alloc hCap hLen hWidth hSize hId hOff hAcc hBytes hAlign hInit =>
    have hH : heapBufValidInMem m isMut (.int w s) p cap len = .ok () := by
      unfold heapBufValidInMem
      rw [hWidth, layout_int]
      dsimp only
      rw [intSize_beq, intSize, hId]
      dsimp only
      rw [hAcc.find]
      dsimp only
      refine stepF rfl (stepF (by rw [ble_of_le hLen]; rfl)
        (stepF (not_true_false (ble_of_le hSize)) (stepF rfl
        (stepF (natBeq_false hCap) (stepF ?_ (stepF ?_
        (stepT rfl (stepF ?_ rfl))))))))
      · rw [hOff, hAcc.live, hAcc.aligned]
        unfold isInBounds
        rw [ble_of_le hAcc.bounds]
        rfl
      · cases hM : isMut with
        | false => rfl
        | true => rw [hAcc.mutOk hM]; rfl
      · rw [hOff]
        exact not_true_false hInit
    unfold ownedHeapBufValidInMem
    rw [hH, layout_int]
    dsimp only
    rw [intSize_beq, hId]
    dsimp only
    rw [hAcc.find]
    dsimp only
    refine stepF (natBeq_false hCap) (stepF ?_ rfl)
    rw [hOff, hBytes, hAlign, intSize, Anneal.InitLemmas.nat_beq_refl,
      Anneal.InitLemmas.nat_beq_refl, Anneal.InitLemmas.nat_beq_refl]
    rfl

/-! ## A `Vec` behind a reference -/

/-- The `Vec` at `p`, which is in the allocation `a` with id `aid`, has the
handle `vm`, whose buffer holds valid integers and is another allocation. -/
structure VecAtV2 (m : MemoryState) (isMut : Bool) (w : IntWidth) (s : Bool)
    (p : PtrVal) (vm : VecModel) (aid : AllocId) (a : Allocation) : Prop where
  id : p.allocId = some aid
  acc : AccV2 m isMut aid p.offsetBytes.toNat 24 3 a
  elem : vm.elem = .int w s
  load : loadIndirectV2 m (.vec (.int w s)) ⟨aid, p.offsetBytes.toNat⟩ =
    .ok (some (.vec vm.ptr vm.cap vm.len))
  capLt : Nat.blt vm.cap.toNat isizeMaxBytes = true
  buf : IntBufV2 m isMut w vm.ptr vm.cap vm.len
  ne : vm.ptr.allocId ≠ some aid

/-- The allocations visited after entering the buffer `p`. -/
@[expose] def visEnter (p : PtrVal) (vis : List AllocId) : List AllocId :=
  match p.allocId with
  | some b => b :: vis
  | none => vis

/-- A walk over a `Vec` of integers that succeeds. The contents of the buffer
own nothing, so `heapRec` is not used. -/
theorem vecWalk_inv {m : MemoryState} {isMut : Bool}
    {heapRec : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    {w : IntWidth} {s : Bool} {vis vis' : List AllocId} {bp : PtrVal}
    {c l : UInt64}
    (h : recOwnedWalkV2 m isMut heapRec none vis (.vec (.int w s))
      (.vec bp c l) = .ok vis') :
    Nat.blt c.toNat isizeMaxBytes = true ∧ IntBufV2 m isMut w bp c l ∧
      (∀ b, bp.allocId = some b → allocIdListContains b vis = false) ∧
      vis' = visEnter bp vis := by
  change (if !Nat.blt c.toNat isizeMaxBytes then
      Except.error FaultKind.undefined
    else recEnterBufV2 m isMut heapRec vis (.int w s) bp c l) = _ at h
  let ⟨hC, h⟩ := of_err_ite h
  unfold recEnterBufV2 at h
  dsimp only at h
  unfold visEnter
  cases hB : bp.allocId with
  | none =>
    rw [hB] at h
    dsimp only at h
    cases hO : ownedHeapBufValidInMem m isMut (.int w s) bp c l with
    | error k => rw [hO] at h; cases h
    | ok u =>
      rw [hO] at h
      cases h
      exact ⟨not_false_true hC, intBuf_of_valid hO,
        fun b hb => (by cases hb), rfl⟩
  | some b =>
    rw [hB] at h
    dsimp only at h
    cases hV : allocIdListContains b vis with
    | true => rw [hV] at h; cases h
    | false =>
      rw [hV, iteF false rfl] at h
      dsimp only at h
      cases hO : ownedHeapBufValidInMem m isMut (.int w s) bp c l with
      | error k => rw [hO] at h; cases h
      | ok u =>
        rw [hO] at h
        cases h
        exact ⟨not_false_true hC, intBuf_of_valid hO,
          fun b' hb => (by cases hb; exact hV), rfl⟩

/-- The value of a type of owned data that a reference refers to is checked by
a walk. -/
theorem walk_of_valid {m : MemoryState} {isMut : Bool} {vis : List AllocId}
    {ty : MirTy} {v : Val}
    (h : recOwnedValidFromV2 m isMut vis ty v = .ok ()) :
    ∃ vis', recOwnedWalkV2 m isMut
      (recOwnedValidAtV2 m isMut (m.allocations.length + 1)) none vis ty v =
        .ok vis' := by
  change (match recOwnedWalkV2 m isMut
      (recOwnedValidAtV2 m isMut (m.allocations.length + 1)) none vis ty v with
    | .ok _ => (Except.ok () : Except FaultKind Unit)
    | .error k => Except.error k) = _ at h
  cases hW : recOwnedWalkV2 m isMut
      (recOwnedValidAtV2 m isMut (m.allocations.length + 1)) none vis ty v with
  | error k => rw [hW] at h; cases h
  | ok vis' => exact ⟨vis', rfl⟩

theorem contains_self (aid : AllocId) :
    allocIdListContains aid [aid] = true := by
  unfold allocIdListContains
  rw [Anneal.InitLemmas.nat_beq_refl]
  rfl

/-- A valid reference to a `Vec` of integers. -/
theorem vecAt_of_refValid {m : MemoryState} {r : Mutability} {w : IntWidth}
    {s : Bool} {p : PtrVal}
    (h : refValidInMem m r (.vec (.int w s)) (.ptr p) = .ok ()) :
    ∃ vm aid a, VecAtV2 m (Mutability.beq r .mut) w s p vm aid a := by
  rw [refValidInMem_ptr_eq m r _ p rfl rfl] at h
  unfold refPtrBody at h
  rw [iteF _ (show isCursorOption (.vec (.int w s)) = false from rfl),
    iteF _ (show isKeyEnumReceiverV2 (.vec (.int w s)) = false from rfl)] at h
  let ⟨_, h⟩ := of_err_ite h
  rw [layout_vec] at h
  dsimp only at h
  cases hP : p.allocId with
  | none =>
    rw [hP] at h
    dsimp only at h
    rw [show Nat.blt 0 24 = true from rfl, Bool.or_true] at h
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
      rw [show tyContainsUnsafeCellOrAtomic (.vec (.int w s)) = false from rfl,
        iteF false rfl] at h
      let ⟨hG1, hAl⟩ := or_false_of hG
      let ⟨hLv, hBd⟩ := or_false_of hG1
      have hAcc : AccV2 m (Mutability.beq r .mut) aid p.offsetBytes.toNat 24 3
          a := by
        refine ⟨hF, not_false_true hLv, ?_,
          Nat.le_of_ble_eq_true (not_false_true hBd), not_false_true hAl⟩
        intro hMut
        rw [hMut] at hM
        exact mut_eq (not_false_true hM)
      cases hD : decodeValV2 profileV2TargetEndian (.vec (.int w s))
          ((a.bytes.drop p.offsetBytes.toNat).take 24) with
      | error k => rw [hD] at h; cases h
      | ok o =>
        cases o with
        | none => rw [hD] at h; cases h
        | some d =>
          rw [hD] at h
          dsimp only at h
          cases d with
          | vec bp c l =>
            let ⟨_, h⟩ := walk_of_valid h
            let ⟨hC, hB, hN, _⟩ := vecWalk_inv h
            refine ⟨⟨.int w s, bp, c, l⟩, aid, a, hP, hAcc, rfl, ?_, hC, hB,
              fun hE => ?_⟩
            · unfold loadIndirectV2
              rw [layout_vec]
              dsimp only
              rw [hAcc.read]
              exact hD
            · have hV := hN aid hE
              rw [contains_self] at hV
              cases hV
          | _ => cases h

theorem IntBufV2.frame {m m' : MemoryState} {isMut : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : UInt64} (h : IntBufV2 m isMut w p cap len)
    (hS : SameAtPtr m m' p) : IntBufV2 m' isMut w p cap len :=
  intBuf_of_valid (s := false)
    ((ownedHeapBufValidInMem_congr hS).trans (valid_of_intBuf false h))

theorem IntBufV2.width {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : UInt64} (h : IntBufV2 m isMut w p cap len) :
    p.width = .isize := by
  cases h with
  | empty _ _ hW _ => exact hW
  | alloc _ _ hW _ _ _ _ _ _ _ => exact hW

theorem IntBufV2.len_le {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : UInt64} (h : IntBufV2 m isMut w p cap len) :
    len.toNat ≤ cap.toNat := by
  cases h with
  | empty hC hL _ _ => rw [hC, hL]; exact Nat.le_refl 0
  | alloc _ hL _ _ _ _ _ _ _ _ => exact hL

theorem IntBufV2.size_lt {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : UInt64} (h : IntBufV2 m isMut w p cap len) :
    cap.toNat * w.byteSize < isizeMaxBytes := by
  cases h with
  | empty hC _ _ _ => rw [hC, Nat.zero_mul]; decide
  | alloc _ _ _ hS _ _ _ _ _ _ => exact hS

theorem IntBufV2.cap_lt {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : UInt64} (h : IntBufV2 m isMut w p cap len) :
    Nat.blt cap.toNat isizeMaxBytes = true := by
  refine Nat.ble_eq_true_of_le (Nat.lt_of_le_of_lt ?_ h.size_lt)
  have hM := Nat.mul_le_mul_left cap.toNat (intSize_pos w)
  rw [Nat.mul_one] at hM
  exact hM

/-- Writing a handle over a `Vec` of integers. -/
theorem VecAtV2.store {m m' : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (hS : SameAt m m' aid) {v : VecModel}
    (hE : v.elem = .int w s) (hB : IntBufV2 m' true w v.ptr v.cap v.len)
    (hN : v.ptr.allocId ≠ some aid) :
    ∃ m'' a', writeVecToRef m' p v = .ok m'' ∧
      VecAtV2 m'' true w s p v aid a' ∧
      FramedV2 (fun id => id = aid) m' m'' ∧
      m''.nextAllocId = m'.nextAllocId ∧ (FreshV2 m' → FreshV2 m'') := by
  let ⟨E, hEnc⟩ : ∃ E, encodeValV2 profileV2TargetEndian (.vec (.int w s))
      (.vec v.ptr v.cap v.len) = .ok E := by
    refine ⟨encodeVecHandleV2 .little v.ptr v.cap v.len, ?_⟩
    rw [encodeValV2_vec, hB.width]
    exact stepF rfl (stepF (not_true_false hB.cap_lt) rfl)
  let ⟨hDec, hLen⟩ := decode_encode_vec hEnc
  have hAcc := h.acc.frame hS
  let ⟨m'', hW⟩ := hAcc.write hLen
  let ⟨hNext, hFr, hFresh, _, hFind⟩ := writeBytes_inv hW
  let ⟨a1, hF1, _, _, _, _, hF2⟩ := hFind (by rw [hLen]; rfl)
  have hA1 : a1 = a := by
    have hF := hF1.symm.trans hAcc.find
    injection hF
  rw [hA1] at hF2
  have hBounds := hAcc.bounds
  have hAcc2 : AccV2 m'' true aid p.offsetBytes.toNat 24 3 _ :=
    ⟨hF2, hAcc.live, fun _ => rfl, by
      dsimp only
      rw [splice_len (by rw [hLen]; exact hBounds)]
      exact hBounds, hAcc.aligned⟩
  have hSB : SameAtPtr m' m'' v.ptr := by
    intro b hb
    cases hB with
    | empty _ _ _ hZ =>
      unfold zeroCapPtrValidInMem at hZ
      rw [hb] at hZ
      dsimp only at hZ
      cases hFb : findAllocation b m'.allocations with
      | none => rw [hFb] at hZ; cases hZ
      | some ab =>
        exact sameAt_of_framed hFr hFb (fun hbe => hN (by rw [hb, hbe]))
    | alloc _ _ _ _ hId _ hAc _ _ _ =>
      have hbe : some b = some _ := hb.symm.trans hId
      injection hbe with hbe
      subst hbe
      exact sameAt_of_framed hFr hAc.find (fun hbe => hN (by rw [hb, hbe]))
  refine ⟨m'', _, ?_, ⟨h.id, hAcc2, hE, ?_, hB.cap_lt, hB.frame hSB, hN⟩,
    hFr, hNext, hFresh⟩
  · unfold writeVecToRef
    rw [h.id, hE]
    dsimp only
    unfold storeIndirectV2
    rw [layout_vec]
    dsimp only [VecModel.toVal]
    rw [hEnc]
    exact hW
  · unfold loadIndirectV2
    rw [layout_vec]
    dsimp only
    rw [hAcc2.read]
    dsimp only
    have hRd := splice_read (E := E)
      (D := a.bytes.drop (p.offsetBytes.toNat + E.length))
      (Nat.le_trans (Nat.le_add_right _ 24) hBounds)
    rw [hLen] at hRd
    rw [hLen, hRd]
    exact hDec

theorem contains_ne {b aid : AllocId} (h : b ≠ aid) :
    allocIdListContains b [aid] = false := by
  unfold allocIdListContains
  rw [natBeq_false (fun e => h e.symm)]
  rfl

/-- The walk over a `Vec` of integers whose buffer is not in `vis`. -/
theorem vecWalk_ok {m : MemoryState} {isMut : Bool} {w : IntWidth} (s : Bool)
    {heapRec : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    {vis : List AllocId} {bp : PtrVal} {c l : UInt64}
    (hB : IntBufV2 m isMut w bp c l)
    (hN : ∀ b, bp.allocId = some b → allocIdListContains b vis = false) :
    recOwnedWalkV2 m isMut heapRec none vis (.vec (.int w s)) (.vec bp c l) =
      .ok (visEnter bp vis) := by
  change (if !Nat.blt c.toNat isizeMaxBytes then
      Except.error FaultKind.undefined
    else recEnterBufV2 m isMut heapRec vis (.int w s) bp c l) = _
  rw [hB.cap_lt, iteF (!true) rfl]
  unfold recEnterBufV2 visEnter
  dsimp only
  rw [valid_of_intBuf s hB]
  cases hP : bp.allocId with
  | none => rfl
  | some b =>
    dsimp only
    rw [hN b hP]
    rfl

/-- The converse of `walk_of_valid`. -/
theorem valid_of_walk {m : MemoryState} {isMut : Bool}
    {vis vis' : List AllocId} {ty : MirTy} {v : Val}
    (h : recOwnedWalkV2 m isMut
      (recOwnedValidAtV2 m isMut (m.allocations.length + 1)) none vis ty v =
        .ok vis') :
    recOwnedValidFromV2 m isMut vis ty v = .ok () := by
  change (match recOwnedWalkV2 m isMut
      (recOwnedValidAtV2 m isMut (m.allocations.length + 1)) none vis ty v with
    | .ok _ => (Except.ok () : Except FaultKind Unit)
    | .error k => Except.error k) = _
  rw [h]

/-- The bytes of the handle of a `Vec` behind a reference. -/
theorem VecAtV2.decode {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {s : Bool} {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m isMut w s p vm aid a) :
    decodeValV2 profileV2TargetEndian (.vec (.int w s))
      ((a.bytes.drop p.offsetBytes.toNat).take 24) =
        .ok (some (.vec vm.ptr vm.cap vm.len)) := by
  have hL := h.load
  unfold loadIndirectV2 at hL
  rw [layout_vec] at hL
  dsimp only at hL
  rw [h.acc.read] at hL
  exact hL

theorem VecAtV2.refValid {m : MemoryState} {r : Mutability} {w : IntWidth}
    {s : Bool} {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m (Mutability.beq r .mut) w s p vm aid a) :
    refValidInMem m r (.vec (.int w s)) (.ptr p) = .ok () := by
  have hDec := h.decode
  rw [refValidInMem_ptr_eq m r _ p rfl rfl]
  unfold refPtrBody
  refine stepF rfl ?_
  rw [layout_vec, h.id]
  dsimp only
  rw [h.acc.find]
  dsimp only
  refine stepF rfl (stepF rfl (stepF ?_ (stepF ?_ (stepF rfl ?_))))
  · rw [h.acc.live, h.acc.aligned]
    unfold isInBounds
    rw [ble_of_le h.acc.bounds]
    rfl
  · cases hM : Mutability.beq r .mut with
    | false => rfl
    | true => rw [h.acc.mutOk hM]; rfl
  · rw [hDec]
    exact valid_of_walk (vecWalk_ok s h.buf (fun b hb =>
      contains_ne (fun hE => h.ne (by rw [hb, hE]))))

theorem VecAtV2.read {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {s : Bool} {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m isMut w s p vm aid a) :
    readVecFromRef m isMut (.int w s) p = .ok vm := by
  have hE := h.elem
  have hV : vecRefValidInMem m isMut vm = .ok () := by
    unfold vecRefValidInMem vecBufferValidInMem
    rw [hE]
    exact stepF rfl (stepF (not_true_false h.capLt) (valid_of_intBuf s h.buf))
  unfold readVecFromRef
  refine stepF rfl ?_
  have hR : refValidInMem m (if isMut = true then Mutability.mut
      else Mutability.shared) (.vec (.int w s)) (.ptr p) = .ok () := by
    cases isMut with
    | false => exact h.refValid (r := .shared)
    | true => exact h.refValid (r := .mut)
  dsimp only
  rw [hR, h.id]
  dsimp only
  rw [h.load]
  dsimp only
  cases vm with
  | mk elem ptr cap len =>
    cases hE
    rw [hV]

/-! ## Growing a buffer -/

theorem mul_size_ne {n : Nat} (w : IntWidth) (h : n ≠ 0) :
    n * w.byteSize ≠ 0 :=
  Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h) (intSize_pos w))

theorem growCap_tail {n d z k : Nat} (hd : n ≤ d)
    (h : (if (Nat.blt (d * z) isizeMaxBytes && Nat.blt d (Nat.pow 2 64)) = true
      then some d else none) = some k) :
    n ≤ k ∧ k * z < isizeMaxBytes ∧ k < Nat.pow 2 64 := by
  cases h1 : Nat.blt (d * z) isizeMaxBytes with
  | false => rw [h1] at h; cases h
  | true =>
    cases h2 : Nat.blt d (Nat.pow 2 64) with
    | false => rw [h1, h2] at h; cases h
    | true =>
      rw [h1, h2] at h
      injection h with h
      subst h
      exact ⟨hd, Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩

/-- The capacity that a growing buffer gets. -/
theorem growCap_spec {w : IntWidth} {c n k : Nat}
    (h : vecGrowCap (intLayout w).size c n = some k) :
    n ≤ k ∧ k * w.byteSize < isizeMaxBytes ∧ k < Nat.pow 2 64 := by
  unfold vecGrowCap at h
  dsimp only at h
  rw [intSize_beq, intSize] at h
  cases h1 : Nat.blt n (Nat.pow 2 64) with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1, iteF (!true) rfl, iteF false rfl] at h
    cases h2 : Nat.blt (n * w.byteSize) isizeMaxBytes with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2, iteF (!true) rfl] at h
      exact growCap_tail (Nat.le_trans (nat_le_max_left n _)
        (nat_le_max_right (c * 2) _)) h

theorem find_none_of_fresh {m : MemoryState} (hF : FreshV2 m) :
    findAllocation m.nextAllocId m.allocations = none := by
  cases h : findAllocation m.nextAllocId m.allocations with
  | none => rfl
  | some a => exact False.elim (Nat.lt_irrefl _ (hF _ a h))

theorem find_append_none {id : AllocId} {R : List Allocation} :
    ∀ {L : List Allocation}, findAllocation id L = none →
      findAllocation id (L ++ R) = findAllocation id R
  | [], _ => rfl
  | a :: L, h => by
    unfold findAllocation at h
    cases hB : Nat.beq a.allocId id with
    | true => rw [hB] at h; cases h
    | false =>
      rw [hB, iteF false rfl] at h
      change (if Nat.beq a.allocId id = true then some a
        else findAllocation id (L ++ R)) = _
      rw [hB, iteF false rfl]
      exact find_append_none h

/-- The allocation that `allocHeapBuffer` adds. -/
theorem allocMem_acc {m : MemoryState} (hF : FreshV2 m) (size al : Nat) :
    AccV2 (allocMem m size al) true m.nextAllocId 0 size al
      ⟨m.nextAllocId, al, .mut, List.replicate size .uninit, true⟩ := by
  refine ⟨?_, rfl, fun _ => rfl, ?_, ?_⟩
  · change findAllocation m.nextAllocId (m.allocations ++ _) = _
    rw [find_append_none (find_none_of_fresh hF)]
    change (if Nat.beq m.nextAllocId m.nextAllocId = true then _ else _) = _
    rw [Anneal.InitLemmas.nat_beq_refl]
    rfl
  · dsimp only
    rw [List.length_replicate, Nat.zero_add]
    exact Nat.le_refl size
  · unfold isAligned
    dsimp only
    rw [ble_of_le (Nat.le_refl al)]
    rw [show Nat.mod 0 (Nat.pow 2 al) = 0 from Nat.zero_mod _]
    rfl

theorem ofNat_toNat {n : Nat} (h : n < Nat.pow 2 64) :
    (UInt64.ofNat n).toNat = n :=
  toNat_uint64_ofNat_lt h

theorem isizeMax_lt : isizeMaxBytes < Nat.pow 2 64 := by decide

theorem count_lt {k : Nat} (w : IntWidth)
    (h : k * w.byteSize < isizeMaxBytes) : k < Nat.pow 2 64 := by
  have hM := Nat.mul_le_mul_left k (intSize_pos w)
  rw [Nat.mul_one] at hM
  exact Nat.lt_trans (Nat.lt_of_le_of_lt hM h) isizeMax_lt

/-- A fresh allocation of `k` integers is an empty buffer. -/
theorem intBuf_new0 {m : MemoryState} {w : IntWidth} {k n : Nat}
    (hF : FreshV2 m) (hK : k * w.byteSize < isizeMaxBytes) (hK0 : k ≠ 0)
    (hN : n ≤ k) (hZ : Nat.beq (n * w.byteSize) 0 = true) :
    IntBufV2 (allocMem m (k * w.byteSize) (intLayout w).alignLog2) true w
      ⟨some m.nextAllocId, 0, .isize⟩ (UInt64.ofNat k) (UInt64.ofNat n) := by
  have hAcc := allocMem_acc hF (k * w.byteSize) (intLayout w).alignLog2
  have hK64 := ofNat_toNat (count_lt w hK)
  have hN64 := ofNat_toNat (Nat.lt_of_le_of_lt hN (count_lt w hK))
  refine .alloc (aid := m.nextAllocId)
    (a := ⟨m.nextAllocId, (intLayout w).alignLog2, .mut,
      List.replicate (k * w.byteSize) .uninit, true⟩)
    ?_ ?_ rfl ?_ rfl rfl ?_ ?_ rfl ?_
  · rw [hK64]; exact hK0
  · rw [hK64, hN64]; exact hN
  · rw [hK64]; exact hK
  · rw [hK64]; exact hAcc
  · rw [hK64]; exact List.length_replicate
  · rw [hN64, Nat.eq_of_beq_eq_true hZ]; rfl

/-- A fresh allocation of `k` integers can be filled with the bytes `bs` of
`n` of them. -/
theorem intBuf_new {m : MemoryState} {w : IntWidth} {k n : Nat}
    {bs : List AllocByte} (hF : FreshV2 m)
    (hK : k * w.byteSize < isizeMaxBytes) (hK0 : k ≠ 0) (hN : n ≤ k)
    (hZ : Nat.beq (n * w.byteSize) 0 = false)
    (hLen : bs.length = n * w.byteSize) (hInit : isSliceAllInit bs = true) :
    ∃ m1, writeBytes (allocMem m (k * w.byteSize) (intLayout w).alignLog2)
          ⟨m.nextAllocId, 0⟩ (intLayout w).alignLog2 bs = .ok m1 ∧
      IntBufV2 m1 true w ⟨some m.nextAllocId, 0, .isize⟩ (UInt64.ofNat k)
        (UInt64.ofNat n) := by
  have hAcc := allocMem_acc hF (k * w.byteSize) (intLayout w).alignLog2
  have hK64 := ofNat_toNat (count_lt w hK)
  have hN64 := ofNat_toNat (Nat.lt_of_le_of_lt hN (count_lt w hK))
  have hLe : n * w.byteSize ≤ k * w.byteSize := Nat.mul_le_mul_right _ hN
  let ⟨m1, hW⟩ := (hAcc.shrink hLe).write hLen
  let ⟨_, _, _, _, hFind⟩ := writeBytes_inv hW
  let ⟨a1, hF1, _, _, _, _, hF2⟩ := hFind (by rw [hLen]; exact hZ)
  have hA1 := hF1.symm.trans hAcc.find
  injection hA1 with hA1
  subst hA1
  dsimp only at hF2
  have hLenNew : ([] ++ bs ++ (List.replicate (k * w.byteSize)
      AllocByte.uninit).drop (0 + bs.length)).length = k * w.byteSize := by
    have hSp := splice_len (L := List.replicate (k * w.byteSize)
      AllocByte.uninit) (E := bs) (n := 0)
      (by rw [List.length_replicate, Nat.zero_add, hLen]; exact hLe)
    rw [List.length_replicate] at hSp
    exact hSp
  refine ⟨m1, hW, .alloc (aid := m.nextAllocId) ?_ ?_ rfl ?_ rfl rfl
    ⟨hF2, rfl, fun _ => rfl, ?_, hAcc.aligned⟩ ?_ rfl ?_⟩
  · rw [hK64]; exact hK0
  · rw [hK64, hN64]; exact hN
  · rw [hK64]; exact hK
  · rw [hK64, Nat.zero_add]
    exact Nat.le_of_eq hLenNew.symm
  · rw [hK64]
    exact hLenNew
  · rw [hN64, ← hLen]
    dsimp only
    rw [List.take_zero, List.nil_append, list_take_append_len _ _ _ rfl]
    exact hInit

theorem take_len_of_le {L : List AllocByte} {n : Nat} (h : n ≤ L.length) :
    (L.take n).length = n := list_len_take_of_le L n h

/-- The bytes of the elements of a nonempty buffer can be read. -/
theorem IntBufV2.readAll {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : UInt64} (h : IntBufV2 m isMut w p cap len)
    (hZ : Nat.beq (len.toNat * w.byteSize) 0 = false) :
    ∃ aid bs, p.allocId = some aid ∧
      readBytes m ⟨aid, p.offsetBytes.toNat⟩ (len.toNat * w.byteSize)
        (intLayout w).alignLog2 = .ok bs ∧
      bs.length = len.toNat * w.byteSize ∧ isSliceAllInit bs = true := by
  cases h with
  | empty _ hLen _ _ => rw [hLen, Nat.zero_mul] at hZ; cases hZ
  | alloc hCap hLen hWidth hSize hId hOff hAcc hBytes hAlign hInit =>
    have hLe : len.toNat * w.byteSize ≤ cap.toNat * w.byteSize :=
      Nat.mul_le_mul_right _ hLen
    refine ⟨_, _, hId, ?_, ?_, hInit⟩
    · rw [hOff]
      exact (hAcc.shrink hLe).read
    · exact take_len_of_le (by rw [hBytes]; exact hLe)

/-- The buffer of a growing `Vec` can be freed. -/
theorem IntBufV2.retire {m : MemoryState} {w : IntWidth} {p : PtrVal}
    {cap len : UInt64} (h : IntBufV2 m true w p cap len) (hF : FreshV2 m) :
    ∃ m1, (Nat.beq cap.toNat 0 = true ∧ m1 = m ∨
        Nat.beq cap.toNat 0 = false ∧ retireHeapBuffer m p = .ok m1) ∧
      FreshV2 m1 ∧ m1.nextAllocId = m.nextAllocId := by
  cases h with
  | empty hCap _ _ _ => exact ⟨m, .inl ⟨by rw [hCap]; rfl, rfl⟩, hF, rfl⟩
  | alloc hCap hLen hWidth hSize hId hOff hAcc hBytes hAlign hInit =>
    have hD : ∃ m1, retireHeapBuffer m p = .ok m1 := by
      unfold retireHeapBuffer
      rw [hId, hOff]
      dsimp only
      unfold deallocateStack
      dsimp only
      rw [hAcc.find]
      dsimp only
      rw [hAcc.live, hAcc.mutOk rfl]
      exact ⟨_, rfl⟩
    let ⟨m1, hD⟩ := hD
    have hD' := hD
    unfold retireHeapBuffer at hD'
    rw [hId] at hD'
    let ⟨hN, _, hF'⟩ := deallocateStack_inv hD'
    exact ⟨m1, .inr ⟨natBeq_false hCap, hD⟩, hF' hF, hN⟩

/-- `m1` and `v1` are `m` and `v` after the buffer of `v` has grown to at least
`n` elements: it was large enough, or it is now a new allocation, and an
allocation of `m` other than the old buffer is unchanged. -/
structure GrownV2 (m m1 : MemoryState) (w : IntWidth) (v v1 : VecModel)
    (n : Nat) : Prop where
  buf : IntBufV2 m1 true w v1.ptr v1.cap v1.len
  cap : n ≤ v1.cap.toNat
  len : v1.len = v.len
  elem : v1.elem = v.elem
  fresh : FreshV2 m1
  moved : (n ≤ v.cap.toNat ∧ v1.ptr = v.ptr) ∨
    v1.ptr.allocId = some m.nextAllocId
  framed : FramedV2 (fun id => some id = v.ptr.allocId ∧ v.cap.toNat ≠ 0) m m1

/-- Growing a buffer of integers for `n` elements panics or succeeds. -/
theorem ensure_int {m : MemoryState} {w : IntWidth} {v : VecModel} {n : Nat}
    (hF : FreshV2 m) (hB : IntBufV2 m true w v.ptr v.cap v.len)
    (hn : v.len.toNat ≤ n) :
    ensureVecCapacityOutcome m (intLayout w) v n = none ∨
      ∃ m1 v1, ensureVecCapacityOutcome m (intLayout w) v n =
          some (.ok (m1, v1)) ∧ GrownV2 m m1 w v v1 n := by
  cases hC : Nat.ble n v.cap.toNat with
  | true =>
    have hLe := Nat.le_of_ble_eq_true hC
    refine .inr ⟨m, v, ?_, hB, hLe, rfl, rfl, hF, .inl ⟨hLe, rfl⟩,
      fun _ _ h _ => h⟩
    unfold ensureVecCapacityOutcome
    exact stepF (not_true_false (ble_of_le hn)) (stepF (intSize_beq w)
      (stepT hC rfl))
  | false =>
    cases hG : vecGrowCap (intLayout w).size v.cap.toNat n with
    | none =>
      refine .inl ?_
      unfold ensureVecCapacityOutcome
      refine stepF (not_true_false (ble_of_le hn)) (stepF (intSize_beq w)
        (stepF hC ?_))
      rw [hG]
    | some k =>
      let ⟨hk, hkS, _⟩ := growCap_spec hG
      have hLt : v.cap.toNat < n :=
        (Anneal.InitLemmas.nat_ble_false_iff n v.cap.toNat).mp hC
      have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (Nat.lt_of_lt_of_le hLt hk))
      have hkL : n ≤ (UInt64.ofNat k).toNat := by
        rw [ofNat_toNat (count_lt w hkS)]
        exact hk
      let ⟨mR, hRet, hFR, hNR⟩ := hB.retire hF
      let v1 : VecModel := { v with
        ptr := ⟨some m.nextAllocId, 0, .isize⟩, cap := UInt64.ofNat k }
      cases hZ : Nat.beq (v.len.toNat * w.byteSize) 0 with
      | true =>
        have hNew := intBuf_new0 (w := w) hFR hkS hk0 (Nat.le_trans hn hk) hZ
        rw [uint64_ofNat_toNat, hNR] at hNew
        have hEq : ensureVecCapacityOutcome m (intLayout w) v n =
            some (.ok (allocMem mR (k * w.byteSize) (intLayout w).alignLog2,
              v1)) := by
          unfold ensureVecCapacityOutcome
          refine stepF (not_true_false (ble_of_le hn))
            (stepF (intSize_beq w) (stepF hC ?_))
          rw [hG]
          dsimp only
          rw [intSize, hZ]
          repeat rw [iteT true rfl]
          dsimp only
          cases hRet with
          | inl hR => rw [hR.1, hR.2]; rfl
          | inr hR =>
            rw [hR.1, iteF false rfl, hR.2]
            dsimp only
            rw [allocHeapBuffer_eq, hNR]
            rfl
        let ⟨_, _, _, _, hFr, _⟩ := ensureVecCapacity_inv hF hEq
        refine .inr ⟨_, v1, hEq, hNew, hkL, rfl, rfl, allocMem_fresh hFR,
          .inr rfl, ?_⟩
        cases hRet with
        | inl hR =>
          rw [hR.2]
          exact fun id a hA _ => allocMem_framed id a hA (fun h => h)
        | inr hR =>
          exact fun id a hA hNot =>
            hFr id a hA (fun hE => hNot ⟨hE, beq_ne hR.1⟩)
      | false =>
        let ⟨oid, bs, hOid, hRead, hBsLen, hBsInit⟩ := hB.readAll hZ
        let ⟨m3, hWr, hNew⟩ := intBuf_new (w := w) hFR hkS hk0
          (Nat.le_trans hn hk) hZ hBsLen hBsInit
        rw [uint64_ofNat_toNat, hNR] at hNew
        have hEq : ensureVecCapacityOutcome m (intLayout w) v n =
            some (.ok (m3, v1)) := by
          unfold ensureVecCapacityOutcome
          refine stepF (not_true_false (ble_of_le hn))
            (stepF (intSize_beq w) (stepF hC ?_))
          rw [hG]
          dsimp only
          rw [intSize, hZ]
          repeat rw [iteF false rfl]
          rw [hOid]
          dsimp only
          rw [hRead]
          dsimp only
          cases hRet with
          | inl hR =>
            rw [hR.1, iteT true rfl, ← hR.2]
            dsimp only
            rw [allocHeapBuffer_eq]
            dsimp only
            rw [hWr, hNR]
            rfl
          | inr hR =>
            rw [hR.1, iteF false rfl, hR.2]
            dsimp only
            rw [allocHeapBuffer_eq]
            dsimp only
            rw [hWr, hNR]
            rfl
        let ⟨_, _, _, hFresh, hFr, _⟩ := ensureVecCapacity_inv hF hEq
        have hCap0 : v.cap.toNat ≠ 0 := fun h0 => by
          have hL := hB.len_le
          rw [h0] at hL
          rw [Nat.eq_zero_of_le_zero hL, Nat.zero_mul] at hZ
          cases hZ
        exact .inr ⟨m3, v1, hEq, hNew, hkL, rfl, rfl, hFresh, .inr rfl,
          fun id a hA hNot => hFr id a hA (fun hE => hNot ⟨hE, hCap0⟩)⟩

/-! ## Elements of a buffer -/

theorem allInit_map (p : Option AllocId) :
    ∀ bs : List UInt8,
      isSliceAllInit (bs.map (fun b => AllocByte.init b p)) = true
  | [] => rfl
  | _ :: bs => allInit_map p bs

/-- A prefix of `A ++ B` is initialized if its parts in `A` and `B` are. -/
theorem init_take_append {B : List AllocByte} :
    ∀ {A : List AllocByte} {k : Nat}, isSliceAllInit (A.take k) = true →
      isSliceAllInit (B.take (k - A.length)) = true →
      isSliceAllInit ((A ++ B).take k) = true
  | [], _, _, hB => hB
  | _ :: _, 0, _, _ => rfl
  | .uninit :: _, _ + 1, hA, _ => by cases hA
  | .init _ _ :: A, k + 1, hA, hB => by
    rw [List.length_cons, Nat.add_sub_add_right] at hB
    exact init_take_append (A := A) (k := k) hA hB

/-- An integer encodes to initialized bytes of its size. -/
theorem encode_int {w : IntWidth} {s : Bool} {v : Val}
    (h : checkValV2 v (.int w s) = true) :
    ∃ bs, encodeValV2 profileV2TargetEndian (.int w s) v = .ok bs ∧
      bs.length = w.byteSize ∧ isSliceAllInit bs = true := by
  let ⟨bits, hV, _⟩ := checkValV2_int_iff.mp h
  subst hV
  refine ⟨(encodeUInt profileV2TargetEndian w.byteSize bits.toNat).map
    (fun b => AllocByte.init b none), ?_, ?_, allInit_map none _⟩
  · change (if (!checkValV2 (.scalar ⟨w, s, bits⟩) (.int w s)) = true
      then Except.error FaultKind.unsupported
      else encodeVal profileV2TargetEndian (.int w s) (.scalar ⟨w, s, bits⟩)) =
        _
    refine stepF (not_true_false h) ?_
    unfold encodeVal
    exact stepF (not_true_false h) rfl
  · rw [Anneal.MirWp.LeBytesBridge.list_length_map]
    exact Anneal.MirWp.LeBytesBridge.encodeUInt_length _ _ _

/-- The bytes of `count` elements of a buffer, starting at `idx`. -/
theorem IntBufV2.readElems {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : UInt64} (h : IntBufV2 m isMut w p cap len)
    {idx count : Nat} (hLe : idx + count ≤ len.toNat) :
    ∃ bs, readBufBytesV2 m (intLayout w) p idx count = .ok bs ∧
      bs.length = count * w.byteSize ∧ isSliceAllInit bs = true := by
  unfold readBufBytesV2
  rw [intSize]
  cases hZ : Nat.beq (count * w.byteSize) 0 with
  | true => exact ⟨[], rfl, (Nat.eq_of_beq_eq_true hZ).symm, rfl⟩
  | false =>
    cases h with
    | empty _ hLen _ _ =>
      rw [hLen] at hLe
      have h0 : count = 0 := Nat.eq_zero_of_add_eq_zero_left
        (Nat.eq_zero_of_le_zero hLe)
      rw [h0, Nat.zero_mul] at hZ
      cases hZ
    | alloc hCap hLen hWidth hSize hId hOff hAcc hBytes hAlign hInit =>
      have hAcc' := hAcc.elems (Nat.le_trans hLe hLen)
      rw [hId, hOff, Nat.zero_add]
      refine ⟨_, hAcc'.read, list_drop_take_len _ _ _ hAcc'.bounds, ?_⟩
      have hSub := isSliceAllInit_drop_take 0 (len.toNat * w.byteSize)
        (idx * w.byteSize) (count * w.byteSize) _
        (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hLe) hInit
      rw [Nat.zero_add] at hSub
      exact hSub

/-- One element of a buffer. -/
theorem IntBufV2.readElem {m : MemoryState} {isMut : Bool} {w : IntWidth}
    (s : Bool) {p : PtrVal} {cap len : UInt64}
    (h : IntBufV2 m isMut w p cap len) {idx : Nat} (hLt : idx < len.toNat) :
    ∃ v, readBufElemV2 m (.int w s) (intLayout w) p idx = .ok v ∧
      checkValV2 v (.int w s) = true := by
  let ⟨bs, hRd, hLen, hInit⟩ := h.readElems (idx := idx) (count := 1) hLt
  rw [Nat.one_mul] at hLen
  let ⟨bits, hDec, hChk⟩ := decode_int (s := s) hLen hInit
  refine ⟨_, ?_, hChk⟩
  unfold readBufBytesV2 at hRd
  rw [intSize, Nat.one_mul, natBeq_false (Nat.ne_of_gt (intSize_pos w)),
    iteF false rfl] at hRd
  unfold readBufElemV2
  rw [intSize_beq]
  dsimp only
  rw [iteF false rfl]
  cases hP : p.allocId with
  | none => rw [hP] at hRd; cases hRd
  | some aid =>
    rw [hP] at hRd
    dsimp only at hRd
    dsimp only
    unfold loadIndirectV2
    rw [layout_int]
    dsimp only
    rw [intSize, hRd]
    dsimp only
    rw [hDec]

/-- Writing `n` initialized elements at `idx`, at most at the end. The length
can then be anything up to the end of the new or of the old elements. -/
theorem IntBufV2.writeElems {m : MemoryState} {w : IntWidth} {p : PtrVal}
    {cap len : UInt64} (h : IntBufV2 m true w p cap len) {idx n : Nat}
    {bs : List AllocByte} (hBs : bs.length = n * w.byteSize)
    (hInitBs : isSliceAllInit bs = true) (hIdx : idx ≤ len.toNat)
    (hEnd : idx + n ≤ cap.toNat) {len' : UInt64}
    (hLen' : len'.toNat ≤ idx + n ∨ len'.toNat ≤ len.toNat)
    (hCap' : cap.toNat = 0 → len'.toNat = 0) :
    ∃ m1, writeBufBytesV2 m (intLayout w) p idx bs = .ok m1 ∧
      IntBufV2 m1 true w p cap len' ∧
      FramedV2 (fun id => some id = p.allocId) m m1 ∧
      m1.nextAllocId = m.nextAllocId ∧ (FreshV2 m → FreshV2 m1) := by
  cases h with
  | empty hCap hLen hWidth hPtr =>
    have hn : n = 0 := by
      rw [hCap] at hEnd
      exact Nat.eq_zero_of_add_eq_zero_left (Nat.eq_zero_of_le_zero hEnd)
    rw [hn, Nat.zero_mul] at hBs
    cases bs with
    | cons b bs => cases hBs
    | nil =>
      exact ⟨m, rfl, .empty hCap (hCap' hCap) hWidth hPtr,
        fun _ _ hF _ => hF, rfl, fun hF => hF⟩
  | alloc hCap hLen hWidth hSize hId hOff hAcc hBytes hAlign hInit =>
    have hLenLe : len'.toNat ≤ cap.toNat :=
      hLen'.elim (Nat.le_trans · hEnd) (Nat.le_trans · hLen)
    cases bs with
    | nil =>
      have hn : n = 0 := by
        cases n with
        | zero => rfl
        | succ k => exact absurd hBs.symm (mul_size_ne w (Nat.succ_ne_zero k))
      rw [hn, Nat.add_zero] at hLen'
      refine ⟨m, rfl, .alloc hCap hLenLe hWidth hSize hId hOff hAcc hBytes
        hAlign ?_, fun _ _ hF _ => hF, rfl, fun hF => hF⟩
      have hT := isSliceAllInit_take (len'.toNat * w.byteSize) _ hInit
      rw [list_take_take_le _ _ _ (Nat.mul_le_mul_right _
        (hLen'.elim (Nat.le_trans · hIdx) id))] at hT
      exact hT
    | cons b bs0 =>
      have hAcc' := hAcc.elems hEnd
      let ⟨m1, hW⟩ := hAcc'.write hBs
      let ⟨hNext, hFr, hFresh, _, hFind⟩ := writeBytes_inv hW
      let ⟨a1, hF1, _, _, _, _, hF2⟩ := hFind rfl
      have hA1 := hF1.symm.trans hAcc.find
      injection hA1 with hA1
      subst hA1
      have hB := hAcc'.bounds
      have hSpLen := splice_len (L := a1.bytes) (E := b :: bs0)
        (n := idx * w.byteSize) (by rw [hBs]; exact hB)
      refine ⟨m1, ?_, .alloc hCap hLenLe hWidth hSize hId hOff
        ⟨hF2, hAcc.live, fun _ => rfl, ?_, hAcc.aligned⟩ ?_ hAlign ?_, ?_,
        hNext, hFresh⟩
      · unfold writeBufBytesV2
        rw [hId, hOff, intSize, Nat.zero_add]
        exact hW
      · dsimp only
        rw [hSpLen]
        exact hAcc.bounds
      · dsimp only
        rw [hSpLen]
        exact hBytes
      · dsimp only
        have hX : (a1.bytes.take (idx * w.byteSize)).length =
            idx * w.byteSize :=
          take_len_of_le (Nat.le_trans (Nat.le_add_right _ _) hB)
        have hXY : isSliceAllInit (a1.bytes.take (idx * w.byteSize) ++
            (b :: bs0)) = true := by
          refine Anneal.Stdlib.Mem.isSliceAllInit_append ?_ hInitBs
          have hT := isSliceAllInit_take (idx * w.byteSize) _ hInit
          rw [list_take_take_le _ _ _ (Nat.mul_le_mul_right _ hIdx)] at hT
          exact hT
        refine init_take_append (isSliceAllInit_take _ _ hXY) ?_
        rw [List.length_append, hX, hBs, ← Nat.add_mul, ← Nat.sub_mul]
        cases hLen' with
        | inl hLe =>
          rw [Nat.sub_eq_zero_of_le hLe, Nat.zero_mul, List.take_zero]
          rfl
        | inr hLe =>
          cases Nat.le_total len'.toNat (idx + n) with
          | inl hLe =>
            rw [Nat.sub_eq_zero_of_le hLe, Nat.zero_mul, List.take_zero]
            rfl
          | inr hGe =>
            have hSub := isSliceAllInit_drop_take 0 (len.toNat * w.byteSize)
              ((idx + n) * w.byteSize) ((len'.toNat - (idx + n)) * w.byteSize)
              a1.bytes
              (by
                rw [← Nat.add_mul, Nat.add_sub_of_le hGe]
                exact Nat.mul_le_mul_right _ hLe)
              hInit
            rw [Nat.zero_add] at hSub
            exact hSub
      · intro id a hF hNe
        exact hFr id a hF (fun hE => hNe (by rw [hE, hId]))

/-! ## Parts of a buffer -/

theorem IntBufV2.truncate {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {p : PtrVal} {cap len len' : UInt64} (h : IntBufV2 m isMut w p cap len)
    (hLe : len'.toNat ≤ len.toNat) : IntBufV2 m isMut w p cap len' := by
  cases h with
  | empty hCap hLen hWidth hPtr =>
    rw [hLen] at hLe
    exact .empty hCap (Nat.eq_zero_of_le_zero hLe) hWidth hPtr
  | alloc hCap hLen hWidth hSize hId hOff hAcc hBytes hAlign hInit =>
    refine .alloc hCap (Nat.le_trans hLe hLen) hWidth hSize hId hOff hAcc
      hBytes hAlign ?_
    have hT := isSliceAllInit_take (len'.toNat * w.byteSize) _ hInit
    rw [list_take_take_le _ _ _ (Nat.mul_le_mul_right _ hLe)] at hT
    exact hT

/-- A pointer to an element of a buffer, or just past its end. -/
theorem IntBufV2.advance {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : UInt64} (h : IntBufV2 m isMut w p cap len)
    {n : Nat} (hLe : n ≤ cap.toNat) :
    ∃ q, ptrAdvanceElem m (intLayout w).size p n = .ok q ∧
      q.allocId = p.allocId ∧ q.width = p.width ∧
      q.offsetBytes.toNat = p.offsetBytes.toNat + n * w.byteSize := by
  unfold ptrAdvanceElem
  rw [intSize_beq, iteF false rfl, intSize]
  unfold ptrAddInMem
  dsimp only
  have hLt : n * w.byteSize < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hLe) h.size_lt
  rw [show Nat.blt (n * w.byteSize) isizeMaxBytes = true from ble_of_le hLt,
    iteF (!true) rfl]
  cases h with
  | empty hCap hLen hWidth hPtr =>
    rw [hCap] at hLe
    have hn := Nat.eq_zero_of_le_zero hLe
    rw [hn, Nat.zero_mul, Nat.add_zero]
    cases hP : p.allocId with
    | none => exact ⟨p, rfl, hP, rfl, rfl⟩
    | some aid =>
      dsimp only
      unfold zeroCapPtrValidInMem at hPtr
      rw [hP] at hPtr
      dsimp only at hPtr
      cases hF : findAllocation aid m.allocations with
      | none => rw [hF] at hPtr; cases hPtr
      | some a =>
        rw [hF] at hPtr
        dsimp only at hPtr
        let ⟨hG, _⟩ := of_err_ite hPtr
        let ⟨hG1, _⟩ := or_false_of hG
        let ⟨hLv, hBd⟩ := or_false_of hG1
        unfold isInBounds at hBd
        rw [Nat.add_zero] at hBd
        dsimp only
        rw [hLv, hBd, uint64_ofNat_toNat]
        exact ⟨_, rfl, rfl, rfl, rfl⟩
  | alloc hCap hLen hWidth hSize hId hOff hAcc hBytes hAlign hInit =>
    rw [hId]
    dsimp only
    rw [hAcc.find]
    dsimp only
    rw [hAcc.live, hOff, Nat.zero_add, hBytes,
      ble_of_le (Nat.mul_le_mul_right w.byteSize hLe)]
    exact ⟨_, rfl, rfl, rfl, ofNat_toNat (Nat.lt_trans hLt isizeMax_lt)⟩

/-- A range of elements of a buffer is a valid slice. -/
theorem IntBufV2.slice {m : MemoryState} {r : Mutability} {w : IntWidth}
    (s : Bool) {p : PtrVal} {cap len : UInt64}
    (h : IntBufV2 m (Mutability.beq r .mut) w p cap len) {lo n : Nat}
    (hLe : lo + n ≤ len.toNat) :
    ∃ q, ptrAdvanceElem m (intLayout w).size p lo = .ok q ∧
      refValidInMem m r (.slice (.int w s)) (.slicePtr q (UInt64.ofNat n)) =
        .ok () ∧ q.width = .isize := by
  have hCapLe := Nat.le_trans hLe h.len_le
  let ⟨q, hQ, hQId, hQW, hQOff⟩ :=
    h.advance (Nat.le_trans (Nat.le_add_right lo n) hCapLe)
  refine ⟨q, hQ, ?_, hQW.trans h.width⟩
  have hnLe : n ≤ cap.toNat := Nat.le_trans (Nat.le_add_left n lo) hCapLe
  have hLt : n * w.byteSize < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hnLe) h.size_lt
  have hn64 := ofNat_toNat (count_lt w hLt)
  rw [refValidInMem_slice_int_eq, layout_int]
  refine stepF rfl ?_
  dsimp only
  have hRaw : ∃ oa, sliceRefRawCheck m (Mutability.beq r .mut)
      (intLayout w).size (intLayout w).alignLog2 q (UInt64.ofNat n) =
        .ok oa ∧
      ∀ a, oa = some a → isSliceAllInit ((a.bytes.drop q.offsetBytes.toNat).take
        (n * w.byteSize)) = true := by
    unfold sliceRefRawCheck
    dsimp only
    rw [hn64, intSize,
      show Nat.blt (n * w.byteSize) isizeMaxBytes = true from ble_of_le hLt,
      iteF (!true) rfl, hQId, hQOff]
    cases h with
    | empty hCap hLen hWidth hPtr =>
      rw [hLen] at hLe
      have hs := Nat.eq_zero_of_le_zero hLe
      have hn0 : n = 0 := Nat.eq_zero_of_add_eq_zero_left hs
      have hlo0 : lo = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right lo n) hLe)
      rw [hn0, hlo0, Nat.zero_mul, Nat.add_zero]
      unfold zeroCapPtrValidInMem at hPtr
      cases hP : p.allocId with
      | none =>
        rw [hP] at hPtr
        dsimp only at hPtr
        let ⟨hG, _⟩ := of_err_ite hPtr
        let ⟨hZ, hAl⟩ := or_false_of hG
        dsimp only
        rw [hZ, hAl]
        exact ⟨none, rfl, fun a ha => by cases ha⟩
      | some aid =>
        rw [hP] at hPtr
        dsimp only at hPtr
        cases hF : findAllocation aid m.allocations with
        | none => rw [hF] at hPtr; cases hPtr
        | some a =>
          rw [hF] at hPtr
          dsimp only at hPtr
          let ⟨hG, _⟩ := of_err_ite hPtr
          dsimp only
          rw [hF]
          dsimp only
          rw [hG, iteF false rfl, show Nat.blt 0 0 = false from rfl,
            Bool.and_false]
          exact ⟨some a, rfl, fun b hb => by
            cases hb
            rw [List.take_zero]
            rfl⟩
    | alloc hCap hLen hWidth hSize hId hOff hAcc hBytes hAlign hInit =>
      have hAcc' := hAcc.elems hCapLe
      rw [hId, hOff, Nat.zero_add]
      dsimp only
      rw [hAcc.find]
      dsimp only
      unfold isInBounds
      rw [hAcc.live, ble_of_le hAcc'.bounds, hAcc'.aligned,
        iteF (!true || !true || !true) rfl, iteF _ (by
          cases hM : Mutability.beq r .mut with
          | false => rfl
          | true => rw [hAcc.mutOk hM]; exact Bool.and_false _)]
      refine ⟨_, rfl, fun b hb => ?_⟩
      cases hb
      have hSub := isSliceAllInit_drop_take 0 (len.toNat * w.byteSize)
        (lo * w.byteSize) (n * w.byteSize) _
        (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hLe) hInit
      rw [Nat.zero_add] at hSub
      exact hSub
  let ⟨oa, hOa, hOaInit⟩ := hRaw
  unfold sliceFromRawPartsCheck
  dsimp only
  rw [hOa]
  cases oa with
  | none => rfl
  | some a =>
    dsimp only
    rw [hn64, intSize, hOaInit a rfl]
    rfl

/-- All elements of a buffer are a valid slice. -/
theorem IntBufV2.whole {m : MemoryState} {r : Mutability} {w : IntWidth}
    (s : Bool) {p : PtrVal} {cap len : UInt64}
    (h : IntBufV2 m (Mutability.beq r .mut) w p cap len) :
    refValidInMem m r (.slice (.int w s)) (.slicePtr p len) = .ok () := by
  let ⟨q, hQ, hV, _⟩ := h.slice s (lo := 0) (n := len.toNat)
    (Nat.le_of_eq (Nat.zero_add _))
  let ⟨q', hQ', hId, hW, hOff⟩ := h.advance (Nat.zero_le _)
  rw [hQ] at hQ'
  injection hQ' with hE
  subst hE
  rw [Nat.zero_mul, Nat.add_zero] at hOff
  have hO : q.offsetBytes = p.offsetBytes := by
    rw [← uint64_ofNat_toNat q.offsetBytes, hOff, uint64_ofNat_toNat]
  have hP : q = p := by
    cases q
    cases p
    dsimp only at hId hW hO
    rw [hId, hW, hO]
  rw [hP, uint64_ofNat_toNat] at hV
  exact hV

/-- The allocation that a buffer is in exists. -/
theorem IntBufV2.found {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {p : PtrVal} {cap len : UInt64} (h : IntBufV2 m isMut w p cap len)
    {b : AllocId} (hb : p.allocId = some b) :
    ∃ a, findAllocation b m.allocations = some a := by
  cases h with
  | empty _ _ _ hZ =>
    unfold zeroCapPtrValidInMem at hZ
    rw [hb] at hZ
    dsimp only at hZ
    cases hF : findAllocation b m.allocations with
    | none => rw [hF] at hZ; cases hZ
    | some a => exact ⟨a, rfl⟩
  | alloc _ _ _ _ hId _ hAc _ _ _ =>
    have hbe := hb.symm.trans hId
    injection hbe with hbe
    subst hbe
    exact ⟨_, hAc.find⟩

/-- A change of memory outside a buffer keeps the buffer. -/
theorem IntBufV2.framed {W : AllocId → Prop} {m m' : MemoryState}
    {isMut : Bool} {w : IntWidth} {p : PtrVal} {cap len : UInt64}
    (h : IntBufV2 m isMut w p cap len) (hFr : FramedV2 W m m')
    (hN : ∀ b, p.allocId = some b → ¬ W b) : IntBufV2 m' isMut w p cap len :=
  h.frame (fun b hb =>
    let ⟨_, hF⟩ := h.found hb
    sameAt_of_framed hFr hF (hN b hb))

/-- A change of memory outside a `Vec` behind a reference keeps it. -/
theorem VecAtV2.framed {W : AllocId → Prop} {m m' : MemoryState}
    {isMut : Bool} {w : IntWidth} {s : Bool} {p : PtrVal} {vm : VecModel}
    {aid : AllocId} {a : Allocation} (h : VecAtV2 m isMut w s p vm aid a)
    (hFr : FramedV2 W m m') (hA : ¬ W aid)
    (hB : ∀ b, vm.ptr.allocId = some b → ¬ W b) :
    VecAtV2 m' isMut w s p vm aid a := by
  have hS : SameAt m m' aid := sameAt_of_framed hFr h.acc.find hA
  exact ⟨h.id, h.acc.frame hS, h.elem,
    (loadIndirectV2_congr (place := ⟨aid, _⟩) hS).trans h.load, h.capLt,
    h.buf.framed hFr hB, h.ne⟩

/-! ## Slices of integers -/

/-- A slice of `len` integers at `p`: either it is empty, or its elements are
initialized bytes of an allocation. -/
inductive IntSliceV2 (m : MemoryState) (isMut : Bool) (w : IntWidth)
    (p : PtrVal) (len : UInt64) : Prop where
  | empty (hLen : len.toNat = 0) : IntSliceV2 m isMut w p len
  | alloc {aid : AllocId} {a : Allocation} (hLen : len.toNat ≠ 0)
      (hSize : len.toNat * w.byteSize < isizeMaxBytes)
      (hId : p.allocId = some aid)
      (hAcc : AccV2 m isMut aid p.offsetBytes.toNat (len.toNat * w.byteSize)
        (intLayout w).alignLog2 a)
      (hInit : isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take
        (len.toNat * w.byteSize)) = true) : IntSliceV2 m isMut w p len

/-- A valid slice of integers has the shape `IntSliceV2`. -/
theorem intSlice_of_valid {m : MemoryState} {r : Mutability} {w : IntWidth}
    {s : Bool} {p : PtrVal} {len : UInt64}
    (h : refValidInMem m r (.slice (.int w s)) (.slicePtr p len) = .ok ()) :
    IntSliceV2 m (Mutability.beq r .mut) w p len := by
  rw [refValidInMem_slice_int_eq, layout_int] at h
  let ⟨_, h⟩ := of_err_ite h
  dsimp only at h
  cases hC : sliceFromRawPartsCheck m (Mutability.beq r .mut)
      (intLayout w).size (intLayout w).alignLog2 p len with
  | error k => rw [hC] at h; cases h
  | ok v =>
    unfold sliceFromRawPartsCheck at hC
    dsimp only at hC
    cases hR : sliceRefRawCheck m (Mutability.beq r .mut) (intLayout w).size
        (intLayout w).alignLog2 p len with
    | error k => rw [hR] at hC; cases hC
    | ok oa =>
      rw [hR] at hC
      unfold sliceRefRawCheck at hR
      dsimp only at hR
      let ⟨hS, hR⟩ := of_err_ite hR
      have hLt := Nat.le_of_ble_eq_true (not_false_true hS)
      rw [intSize] at hLt hR hC
      cases hL : Nat.beq len.toNat 0 with
      | true => exact .empty (Nat.eq_of_beq_eq_true hL)
      | false =>
        have hPos : Nat.blt 0 (len.toNat * w.byteSize) = true :=
          ble_of_le (Nat.pos_of_ne_zero (mul_size_ne w (beq_ne hL)))
        cases hP : p.allocId with
        | none =>
          rw [hP] at hR
          dsimp only at hR
          rw [hPos, Bool.or_true] at hR
          cases hR
        | some aid =>
          rw [hP] at hR
          dsimp only at hR
          cases hF : findAllocation aid m.allocations with
          | none => rw [hF] at hR; cases hR
          | some a =>
            rw [hF] at hR
            dsimp only at hR
            let ⟨hG, hR⟩ := of_err_ite hR
            let ⟨hM, hR⟩ := of_err_ite hR
            injection hR with hR
            subst hR
            dsimp only at hC
            let ⟨hI, _⟩ := of_err_ite hC
            let ⟨hG1, hAl⟩ := or_false_of hG
            let ⟨hLv, hBd⟩ := or_false_of hG1
            refine .alloc (beq_ne hL) hLt hP
              ⟨hF, not_false_true hLv, fun hMut => ?_,
                Nat.le_of_ble_eq_true (not_false_true hBd),
                not_false_true hAl⟩ (not_false_true hI)
            rw [hMut, hPos] at hM
            exact mut_eq (not_false_true hM)

theorem IntSliceV2.size_lt {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {p : PtrVal} {len : UInt64} (h : IntSliceV2 m isMut w p len) :
    len.toNat * w.byteSize < isizeMaxBytes := by
  cases h with
  | empty hLen => rw [hLen, Nat.zero_mul]; decide
  | alloc _ hSize _ _ _ => exact hSize

/-- The elements of a slice can be read, also after a change of memory that
keeps every allocation. -/
theorem IntSliceV2.readElems {m m1 : MemoryState} {isMut : Bool}
    {w : IntWidth} {p : PtrVal} {len : UInt64}
    (h : IntSliceV2 m isMut w p len) (hFr : FramedV2 (fun _ => False) m m1) :
    ∃ bs, readBufBytesV2 m1 (intLayout w) p 0 len.toNat = .ok bs ∧
      bs.length = len.toNat * w.byteSize ∧ isSliceAllInit bs = true := by
  unfold readBufBytesV2
  rw [intSize]
  cases h with
  | empty hLen =>
    rw [hLen, Nat.zero_mul]
    exact ⟨[], rfl, rfl, rfl⟩
  | alloc hLen _ hId hAcc hInit =>
    rw [natBeq_false (mul_size_ne w hLen), iteF false rfl, hId, Nat.zero_mul,
      Nat.add_zero]
    exact ⟨_, (hAcc.frame (sameAt_of_framed hFr hAcc.find (fun hN => hN))).read,
      list_drop_take_len _ _ _ hAcc.bounds, hInit⟩

/-! ## The elements of a buffer as values -/

/-- Bytes that decode as an integer decode to a value of its type. -/
theorem decodeInt_check {w : IntWidth} {s : Bool} {bs : List AllocByte}
    {x : Val} (hLen : bs.length = w.byteSize)
    (h : decodeValV2 profileV2TargetEndian (.int w s) bs = .ok (some x)) :
    checkValV2 x (.int w s) = true := by
  cases hI : initBytes? bs with
  | none =>
    change decodeVal profileV2TargetEndian (.int w s) bs = _ at h
    unfold decodeVal at h
    rw [show layoutOfTy (.int w s) = some (intLayout w) from rfl] at h
    dsimp only at h
    rw [hLen, intSize, Anneal.InitLemmas.nat_beq_refl, iteF (!true) rfl,
      natBeq_false (Nat.ne_of_gt (intSize_pos w)), iteF false rfl, hI] at h
    cases h
  | some raw =>
    let ⟨hD, hC⟩ :=
      Anneal.MirWp.LeBytesBridge.decodeVal_int_of_initBytes?
        profileV2TargetEndian w s hLen hI
    have hE := h.symm.trans hD
    cases hE
    exact hC

theorem decodeElems_int {w : IntWidth} (s : Bool) {bytes : List AllocByte} :
    ∀ (n off : Nat), off + n * w.byteSize ≤ bytes.length →
      isSliceAllInit ((bytes.drop off).take (n * w.byteSize)) = true →
      ∃ es, decodeElemsV2 (.int w s) bytes w.byteSize off n = .ok es ∧
        es.length = n ∧ ∀ e, e ∈ es → checkValV2 e (.int w s) = true
  | 0, _, _, _ => ⟨[], rfl, rfl, fun e he => by cases he⟩
  | n + 1, off, hB, hI => by
    have hS : (n + 1) * w.byteSize = w.byteSize + n * w.byteSize := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hS] at hB hI
    have hLe : off + w.byteSize ≤ bytes.length :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) off) hB
    have hHead := isSliceAllInit_take w.byteSize _ hI
    rw [list_take_take_le _ _ _ (Nat.le_add_right _ _)] at hHead
    let ⟨bits, hD, hC⟩ := decode_int (s := s)
      (list_drop_take_len _ _ _ hLe) hHead
    have hTail := isSliceAllInit_drop w.byteSize _ hI
    rw [list_take_drop, list_drop_drop,
      Anneal.InitLemmas.nat_add_sub_cancel_left] at hTail
    let ⟨es, hE, hL, hAll⟩ := decodeElems_int s n (off + w.byteSize)
      (by rw [Nat.add_assoc]; exact hB) hTail
    refine ⟨.scalar ⟨w, s, bits⟩ :: es, ?_, congrArg Nat.succ hL,
      fun e he => ?_⟩
    · unfold decodeElemsV2
      rw [hD]
      dsimp only
      rw [hE]
    · cases he with
      | head _ => exact hC
      | tail _ h => exact hAll e h

/-- The elements of a buffer decode to integers. -/
theorem IntBufV2.elems {m : MemoryState} {isMut : Bool} {w : IntWidth}
    (s : Bool) {p : PtrVal} {cap len : UInt64}
    (h : IntBufV2 m isMut w p cap len) :
    ∃ es, heapElemsOfV2 m (.int w s) p len.toNat = .ok es ∧
      es.length = len.toNat ∧ ∀ e, e ∈ es → checkValV2 e (.int w s) = true := by
  unfold heapElemsOfV2
  rw [layout_int]
  dsimp only
  cases h with
  | empty hCap hLen hWidth hPtr =>
    rw [hLen]
    cases hP : p.allocId with
    | none => exact ⟨[], rfl, rfl, fun e he => by cases he⟩
    | some b =>
      let ⟨a, hF⟩ := (IntBufV2.empty (len := 0) hCap rfl hWidth hPtr :
        IntBufV2 m isMut w p cap 0).found hP
      dsimp only
      rw [hF]
      exact ⟨[], rfl, rfl, fun e he => by cases he⟩
  | alloc hCap hLen hWidth hSize hId hOff hAcc hBytes hAlign hInit =>
    rw [hId]
    dsimp only
    rw [hAcc.find, intSize, hOff]
    exact decodeElems_int s len.toNat 0
      (by
        rw [Nat.zero_add, hBytes]
        exact Nat.mul_le_mul_right _ hLen) hInit

end Anneal.VecBufV2

end
