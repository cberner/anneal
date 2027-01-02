-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.ConstTableV2
public import Anneal.LoopInvV2.Slice
public import Anneal.SetOpsV2

public section

namespace Anneal.ByteIterV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.VecFrameV2
open Anneal.CallSummaryV2 Anneal.VecBufV2 Anneal.VecOpsV2 Anneal.StructOpsV2
open Anneal.SetOpsV2 Anneal.ConstTableV2 Anneal.LoopInvV2.Slice
open Anneal.MirWp.V2Memory.Internal

/-!
# Loops over the Bytes of a `&mut [u8]` (`Anneal.ByteIterV2`)

`for b in bytes` and `for (i, b) in bytes.iter_mut().enumerate()` keep an
iterator in a local variable and call `Iterator::next` with a `&mut` to it.
`Anneal.LoopInvV2.Slice` proves such a loop from an invariant. This module
states what an invariant says about the iterator, and proves it for the next
iteration.

- `ByteIterV2 m it l c p n` says that the allocation `it` holds the state of an
  iterator over the `n` bytes at `p`. `ByteIterV2.receiver` and
  `ByteIterV2.advance` discharge the call of `next`: it yields a reference to a
  writable byte (`ByteAtV2`) and leaves an iterator over the other bytes.
- `ByteAtV2.read` and `ByteAtV2.write` access that byte. The write leaves the
  iterator intact (`ByteIterV2.wrote`), and every slice of integers valid
  (`KeepsV2.slice`), even one in the same allocation.
- `make_iter`, `make_enumerate`, `into_iter`, `retag_ok`, and `borrow_iter`
  evaluate the code before the loop, and `slice_get` is an unchecked read of
  another slice.
-/

/-! ## Iterator states in memory -/

/-- `&mut [u8]`. -/
abbrev bytesRef : MirTy := .ref .mut (.slice (.int .i8 false))

/-- The eight bytes of the word `x` with provenance `prov`. -/
@[expose] noncomputable def wordBytes (prov : Option AllocId) (x : Nat) :
    List AllocByte :=
  (encodeUInt .little 8 x).map (fun b => AllocByte.init b prov)

/-- The bytes of the wide pointer `(p, n)`. -/
@[expose] noncomputable def sliceBytes (p : PtrVal) (n : UInt64) :
    List AllocByte :=
  wordBytes p.allocId p.offsetBytes.toNat ++ wordBytes none n.toNat

theorem encode_slice {p : PtrVal} (n : UInt64) (hW : p.width = .isize) :
    encodeValV2 profileV2TargetEndian bytesRef (.slicePtr p n) =
      .ok (sliceBytes p n) := by
  change (if (!checkValV2 (.slicePtr p n) bytesRef) = true then
      Except.error FaultKind.unsupported
    else Except.ok (sliceBytes p n)) = _
  rw [checkValV2_slicePtr_iff.mpr ⟨_, _, rfl, hW⟩]
  rfl

theorem decode_slice {p : PtrVal} (n : UInt64) (hW : p.width = .isize) :
    decodeValV2 profileV2TargetEndian bytesRef (sliceBytes p n) =
      .ok (some (.slicePtr p n)) := by
  change decodePtrLikeV2 .little (.slice (.int .i8 false)) (sliceBytes p n) = _
  unfold decodePtrLikeV2
  refine stepT rfl (stepF rfl ?_)
  rw [show (sliceBytes p n).take 8 =
      wordBytes p.allocId p.offsetBytes.toNat from rfl,
    show (sliceBytes p n).drop 8 = wordBytes none n.toNat from rfl]
  unfold wordBytes
  dsimp only
  rw [initBytes_map, readPtrProv_map, initBytes_map]
  dsimp only
  rw [decode_le8, decode_le8]
  cases p with
  | mk a o w =>
    cases hW
    rfl

theorem word_index {i : Nat} (h : i < Nat.pow 2 64) :
    encodeValV2 profileV2TargetEndian (.int .isize false) (uintV .isize i) =
        .ok (wordBytes none i) ∧
      decodeValV2 profileV2TargetEndian (.int .isize false) (wordBytes none i) =
        .ok (some (uintV .isize i)) := by
  have hI : (BitVec.ofNat 128 i).toNat = i := Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true rfl))
  have hC := check_index h
  refine ⟨?_, ?_⟩
  · change (if (!checkValV2 (uintV .isize i) (.int .isize false)) = true
      then Except.error FaultKind.unsupported
      else encodeVal profileV2TargetEndian (.int .isize false)
        (uintV .isize i)) = _
    refine stepF (not_true_false hC) ?_
    unfold encodeVal
    refine stepF (not_true_false hC) ?_
    change Except.ok ((encodeUInt .little 8 (BitVec.ofNat 128 i).toNat).map
      (fun b => AllocByte.init b none)) = _
    rw [hI]
    rfl
  · refine (Anneal.MirWp.LeBytesBridge.decodeVal_int_of_initBytes?
      profileV2TargetEndian .isize false (bs := wordBytes none i)
      (raw := encodeUInt .little 8 i) rfl (initBytes_map none _)).1.trans ?_
    rw [show decodeUInt profileV2TargetEndian (encodeUInt .little 8 i) = i from
      natOfLe_leBytes 8 i h]

/-! The two iterators over bytes are `slice::IterMut<u8>`, whose state is the
slice of the bytes to come, and `Enumerate` of one, whose state is also the
number of the items it has yielded. Below, `c` is `none` for the former and
`some i` for the latter. -/

/-- The type of an iterator's state. -/
@[expose] def iterTy (l : StructLayout) : Option Nat → MirTy
  | none => .struct_ l [bytesRef]
  | some _ => .struct_ l [bytesRef, .int .isize false]

/-- The state of an iterator over the `n` bytes at `p`. -/
@[expose] def iterVal (p : PtrVal) (n : UInt64) : Option Nat → Val
  | none => .tuple [.slicePtr p n]
  | some i => .tuple [.slicePtr p n, uintV .isize i]

/-- The item that such an iterator yields first. -/
@[expose] def iterItem (p : PtrVal) : Option Nat → Val
  | none => .ptr p
  | some i => .tuple [uintV .isize i, .ptr p]

/-- The count after another item. -/
@[expose] def iterNext : Option Nat → Option Nat
  | none => none
  | some i => some (i + 1)

/-- The bytes of the state. -/
@[expose] noncomputable def iterBytes (p : PtrVal) (n : UInt64) :
    Option Nat → List AllocByte
  | none => sliceBytes p n
  | some i => sliceBytes p n ++ wordBytes none i

/-- The size of the state in bytes, and the offsets of its fields. -/
@[expose] def iterSize : Option Nat → Nat
  | none => 16
  | some _ => 24

@[expose] def iterOffsets : Option Nat → List Nat
  | none => [0]
  | some _ => [0, 16]

/-- The items yielded and those to come fit in a `usize`. -/
@[expose] def CountV2 (n : UInt64) : Option Nat → Prop
  | none => True
  | some i => i + n.toNat < Nat.pow 2 64

/-- What is known of the state's type. For a captured type each fact holds by
`rfl`. -/
structure IterTyV2 (l : StructLayout) (c : Option Nat) : Prop where
  state : isSliceIteratorState (iterTy l c) = true
  layout : layoutOfTyV2 (iterTy l c) = some ⟨iterSize c, 3⟩
  size : l.size = iterSize c
  offsets : l.fieldOffsets = iterOffsets c

theorem IterTyV2.next {l : StructLayout} {c : Option Nat}
    (h : IterTyV2 l c) : IterTyV2 l (iterNext c) := by
  cases c with
  | none => exact h
  | some i => exact ⟨h.state, h.layout, h.size, h.offsets⟩

theorem CountV2.lt {n : UInt64} {i : Nat} (h : CountV2 n (some i)) :
    i < Nat.pow 2 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h

theorem iterBytes_length (p : PtrVal) (n : UInt64) (c : Option Nat) :
    (iterBytes p n c).length = iterSize c := by
  cases c <;> rfl

theorem check_slicePtr {p : PtrVal} (n : UInt64) (hW : p.width = .isize) :
    checkValV2 (.slicePtr p n) bytesRef = true :=
  checkValV2_slicePtr_iff.mpr ⟨_, _, rfl, hW⟩

theorem iter_check {l : StructLayout} {c : Option Nat} {p : PtrVal}
    {n : UInt64} (hW : p.width = .isize) (hI : CountV2 n c) :
    checkValV2 (iterVal p n c) (iterTy l c) = true := by
  have hC := check_slicePtr n hW
  cases c with
  | none =>
    change (checkValV2 (.slicePtr p n) bytesRef && true) = true
    rw [hC]
    rfl
  | some i =>
    change (checkValV2 (.slicePtr p n) bytesRef &&
      (checkValV2 (uintV .isize i) (.int .isize false) && true)) = true
    rw [hC, check_index hI.lt]
    rfl

/-- A struct's first field, then the rest. Like `decode_field`, this equation
holds by `rfl`. -/
theorem encode_field (buf : List AllocByte) (off : Nat) (offs : List Nat)
    (t : MirTy) (ts : List MirTy) (v : Val) (vs : List Val) :
    encodeStructFieldsV2 profileV2TargetEndian buf (off :: offs) (t :: ts)
        (v :: vs) =
      match encodeValV2 profileV2TargetEndian t v with
      | .error k => .error k
      | .ok bs =>
        match overwriteBytesAt buf off bs with
        | none => .error .unsupported
        | some buf' =>
          encodeStructFieldsV2 profileV2TargetEndian buf' offs ts vs := rfl

theorem iter_encode {l : StructLayout} {c : Option Nat} {p : PtrVal}
    {n : UInt64} (hT : IterTyV2 l c) (hW : p.width = .isize)
    (hI : CountV2 n c) :
    encodeValV2 profileV2TargetEndian (iterTy l c) (iterVal p n c) =
      .ok (iterBytes p n c) := by
  have hS := encode_slice n hW
  have hC := iter_check (l := l) hW hI
  have hLay := hT.layout
  cases c with
  | none =>
    have hZ : l.size = 16 := hT.size
    have hO : l.fieldOffsets = [0] := hT.offsets
    change (if (!checkValV2 (iterVal p n none) (iterTy l none)) = true then
        Except.error FaultKind.unsupported
      else match layoutOfTyV2 (iterTy l none) with
        | none => Except.error FaultKind.unsupported
        | some _ => encodeStructFieldsV2 profileV2TargetEndian
          (List.replicate l.size .uninit) l.fieldOffsets [bytesRef]
          [.slicePtr p n]) = _
    rw [hC, iteF (!true) rfl, hLay, hZ, hO]
    dsimp only
    rw [encode_field, hS]
    rfl
  | some i =>
    have hZ : l.size = 24 := hT.size
    have hO : l.fieldOffsets = [0, 16] := hT.offsets
    change (if (!checkValV2 (iterVal p n (some i)) (iterTy l (some i))) = true
        then Except.error FaultKind.unsupported
      else match layoutOfTyV2 (iterTy l (some i)) with
        | none => Except.error FaultKind.unsupported
        | some _ => encodeStructFieldsV2 profileV2TargetEndian
          (List.replicate l.size .uninit) l.fieldOffsets
          [bytesRef, .int .isize false]
          [.slicePtr p n, uintV .isize i]) = _
    rw [hC, iteF (!true) rfl, hLay, hZ, hO]
    dsimp only
    rw [encode_field, hS]
    dsimp only
    rw [show overwriteBytesAt (List.replicate 24 .uninit) 0 (sliceBytes p n) =
      some (sliceBytes p n ++ List.replicate 8 .uninit) from rfl]
    dsimp only
    rw [encode_field, (word_index hI.lt).1]
    rfl

/-- A struct's first field, then the rest. -/
theorem decode_first {bytes : List AllocByte} {off : Nat} {offs : List Nat}
    {t : MirTy} {ts : List MirTy} {fl : LayoutData} {v : Val} {vs : List Val}
    (hF : layoutOfTyV2 t = some fl)
    (hV : decodeValV2 profileV2TargetEndian t
      ((bytes.drop off).take fl.size) = .ok (some v))
    (hR : decodeStructFieldsV2 profileV2TargetEndian bytes offs ts =
      .ok (some vs)) :
    decodeStructFieldsV2 profileV2TargetEndian bytes (off :: offs)
      (t :: ts) = .ok (some (v :: vs)) := by
  rw [decode_field, hF]
  dsimp only
  rw [hV, hR]

theorem iter_decode {l : StructLayout} {c : Option Nat} {p : PtrVal}
    {n : UInt64} (hT : IterTyV2 l c) (hW : p.width = .isize)
    (hI : CountV2 n c) :
    decodeValV2 profileV2TargetEndian (iterTy l c) (iterBytes p n c) =
      .ok (some (iterVal p n c)) := by
  have hS := decode_slice n hW
  have hLay := hT.layout
  cases c with
  | none =>
    have hF := decode_first (offs := []) (ts := [])
      (bytes := sliceBytes p n) (off := 0) (t := bytesRef)
      (fl := ⟨16, 3⟩) rfl hS rfl
    unfold iterTy at hLay
    unfold iterTy
    rw [decode_struct, hLay, hT.offsets]
    dsimp only
    refine stepF rfl ?_
    exact (congrArg (fun r => match r with
      | .error k => Except.error k
      | .ok none => .ok none
      | .ok (some vs) => .ok (some (Val.tuple vs))) hF)
  | some i =>
    have hF := decode_first (offs := [16]) (ts := [.int .isize false])
      (bytes := sliceBytes p n ++ wordBytes none i) (off := 0) (t := bytesRef)
      (fl := ⟨16, 3⟩) rfl hS
      (decode_first (offs := []) (ts := []) (fl := ⟨8, 3⟩) rfl
        (word_index hI.lt).2 rfl)
    unfold iterTy at hLay
    unfold iterTy
    rw [decode_struct, hLay, hT.offsets]
    dsimp only
    refine stepF rfl ?_
    exact (congrArg (fun r => match r with
      | .error k => Except.error k
      | .ok none => .ok none
      | .ok (some vs) => .ok (some (Val.tuple vs))) hF)

/-! ## Memory in which bytes were overwritten -/

/-- `B` is as long as `A`, and is initialized wherever `A` is. -/
@[expose] def MoreInitV2 : List AllocByte → List AllocByte → Prop
  | [], [] => True
  | a :: A, b :: B =>
    (isSliceAllInit [a] = true → isSliceAllInit [b] = true) ∧ MoreInitV2 A B
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem MoreInitV2.refl : ∀ A : List AllocByte, MoreInitV2 A A
  | [] => True.intro
  | _ :: A => ⟨fun h => h, MoreInitV2.refl A⟩

theorem MoreInitV2.trans : ∀ {A B C : List AllocByte},
    MoreInitV2 A B → MoreInitV2 B C → MoreInitV2 A C
  | [], [], [], _, _ => True.intro
  | _ :: _, _ :: _, _ :: _, h, k =>
    ⟨fun x => k.1 (h.1 x), MoreInitV2.trans h.2 k.2⟩
  | [], [], _ :: _, _, k => k.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, k => k.elim

theorem MoreInitV2.length : ∀ {A B : List AllocByte},
    MoreInitV2 A B → B.length = A.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg Nat.succ (MoreInitV2.length h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem init_cons {a : AllocByte} {A : List AllocByte}
    (h : isSliceAllInit (a :: A) = true) :
    isSliceAllInit [a] = true ∧ isSliceAllInit A = true := by
  cases a with
  | uninit => cases h
  | init _ _ => exact ⟨rfl, h⟩

theorem cons_init {a : AllocByte} {A : List AllocByte}
    (h : isSliceAllInit [a] = true) (hA : isSliceAllInit A = true) :
    isSliceAllInit (a :: A) = true := by
  cases a with
  | uninit => cases h
  | init _ _ => exact hA

/-- A range that is initialized in `A` is initialized in `B`. -/
theorem MoreInitV2.range : ∀ {A B : List AllocByte} (x n : Nat),
    MoreInitV2 A B → isSliceAllInit ((A.drop x).take n) = true →
      isSliceAllInit ((B.drop x).take n) = true
  | [], [], _, _, _, k => k
  | _ :: _, _ :: _, 0, 0, _, _ => rfl
  | _ :: _, _ :: _, 0, n + 1, h, k =>
    cons_init (h.1 (init_cons k).1)
      (MoreInitV2.range 0 n h.2 (init_cons k).2)
  | _ :: _, _ :: _, x + 1, n, h, k => MoreInitV2.range x n h.2 k
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

/-- Overwriting a part of `A` with initialized bytes. -/
theorem MoreInitV2.splice : ∀ {A E : List AllocByte} {o : Nat},
    isSliceAllInit E = true → o + E.length ≤ A.length →
      MoreInitV2 A (A.take o ++ E ++ A.drop (o + E.length))
  | A, [], 0, _, _ => MoreInitV2.refl A
  | [], _ :: _, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: A, _ :: E, 0, hE, h =>
    ⟨fun _ => (init_cons hE).1, MoreInitV2.splice (A := A) (E := E) (o := 0)
      (init_cons hE).2 (Nat.le_of_succ_le_succ h)⟩
  | [], E, o + 1, _, h => by
    rw [Nat.succ_add] at h
    exact absurd h (Nat.not_succ_le_zero _)
  | a :: A, E, o + 1, hE, h => by
    rw [Nat.succ_add] at h
    rw [Nat.succ_add]
    exact ⟨fun h => h, MoreInitV2.splice (A := A) (E := E) (o := o) hE
      (Nat.le_of_succ_le_succ h)⟩

/-- Outside the allocations `W`, memory `m'` holds what `m` does, except that
bytes may have been overwritten by initialized ones. Unlike `FramedV2`, this
says something about an allocation that was written to: every slice of integers
in it is still valid. -/
@[expose] def KeepsV2 (W : AllocId → Prop) (m m' : MemoryState) : Prop :=
  ∀ id a, findAllocation id m.allocations = some a → ¬ W id →
    ∃ a', findAllocation id m'.allocations = some a' ∧ a'.live = a.live ∧
      a'.mutability = a.mutability ∧ a'.alignLog2 = a.alignLog2 ∧
      MoreInitV2 a.bytes a'.bytes

theorem KeepsV2.of_framed {W : AllocId → Prop} {m m' : MemoryState}
    (h : FramedV2 W m m') : KeepsV2 W m m' :=
  fun id a hA hN => ⟨a, h id a hA hN, rfl, rfl, rfl, MoreInitV2.refl _⟩

theorem KeepsV2.mono {W W' : AllocId → Prop} {m m' : MemoryState}
    (h : KeepsV2 W m m') (hW : ∀ id, W id → W' id) : KeepsV2 W' m m' :=
  fun id a hA hN => h id a hA (fun x => hN (hW id x))

theorem KeepsV2.trans {W : AllocId → Prop} {m m' m'' : MemoryState}
    (h : KeepsV2 W m m') (k : KeepsV2 W m' m'') : KeepsV2 W m m'' := by
  intro id a hA hN
  let ⟨_, hB, h1, h2, h3, h4⟩ := h id a hA hN
  let ⟨c, hC, k1, k2, k3, k4⟩ := k id _ hB hN
  exact ⟨c, hC, k1.trans h1, k2.trans h2, k3.trans h3, h4.trans k4⟩

/-- A write of initialized bytes. -/
theorem KeepsV2.of_write {m m' : MemoryState} {place : MemPlace} {al : Nat}
    {E : List AllocByte} (h : writeBytes m place al E = .ok m')
    (hE : isSliceAllInit E = true) (hPos : Nat.beq E.length 0 = false) :
    KeepsV2 (fun _ => False) m m' := by
  let ⟨_, hFr, _, _, hNew⟩ := writeBytes_inv h
  let ⟨b, hB, hLive, hMut, hBounds, _, hAfter⟩ := hNew hPos
  intro id a hA hN
  cases hId : Nat.beq id place.allocId with
  | false =>
    have hNe : id ≠ place.allocId := beq_ne hId
    exact KeepsV2.of_framed hFr id a hA hNe
  | true =>
    have hEq : id = place.allocId := Nat.eq_of_beq_eq_true hId
    subst hEq
    have hSame := Option.some.inj (hA.symm.trans hB)
    subst hSame
    exact ⟨_, hAfter, rfl, hMut.symm, rfl,
      MoreInitV2.splice hE (Nat.le_of_ble_eq_true hBounds)⟩

/-- A slice of integers stays valid. -/
theorem KeepsV2.slice {W : AllocId → Prop} {m m' : MemoryState}
    (h : KeepsV2 W m m') {r : Mutability} {w : IntWidth} {s : Bool}
    {p : PtrVal} {n : UInt64} (hN : ∀ b, p.allocId = some b → ¬ W b)
    (hV : refValidInMem m r (.slice (.int w s)) (.slicePtr p n) = .ok ()) :
    refValidInMem m' r (.slice (.int w s)) (.slicePtr p n) = .ok () := by
  rw [refValidInMem_slice_int_eq] at hV
  rw [refValidInMem_slice_int_eq]
  let ⟨hG, hV⟩ := of_err_ite hV
  refine stepF hG ?_
  rw [layout_int] at hV
  rw [layout_int]
  dsimp only at hV
  dsimp only
  cases hS : sliceFromRawPartsCheck m (Mutability.beq r .mut)
      (intLayout w).size (intLayout w).alignLog2 p n with
  | error k => rw [hS] at hV; cases hV
  | ok v =>
    have hS' : sliceFromRawPartsCheck m' (Mutability.beq r .mut)
        (intLayout w).size (intLayout w).alignLog2 p n = .ok v := by
      unfold sliceFromRawPartsCheck at hS
      unfold sliceFromRawPartsCheck
      unfold sliceRefRawCheck at hS
      unfold sliceRefRawCheck
      dsimp only at hS
      dsimp only
      cases hT : !Nat.blt (n.toNat * (intLayout w).size) isizeMaxBytes with
      | true => rw [hT] at hS; cases hS
      | false =>
        rw [hT] at hS
        cases hP : p.allocId with
        | none => rw [hP] at hS; exact hS
        | some aid =>
          rw [hP] at hS
          dsimp only at hS
          dsimp only
          cases hA : findAllocation aid m.allocations with
          | none => rw [hA] at hS; cases hS
          | some a =>
            let ⟨a', hA', h1, h2, h3, h4⟩ := h aid a hA (hN aid hP)
            rw [hA] at hS
            rw [hA']
            dsimp only at hS
            dsimp only
            unfold isInBounds isAligned at hS
            unfold isInBounds isAligned
            rw [h1, h2, h3, h4.length]
            cases hC : (!a.live || !Nat.ble (p.offsetBytes.toNat +
                n.toNat * (intLayout w).size) a.bytes.length ||
                !(Nat.ble (intLayout w).alignLog2 a.alignLog2 &&
                  Nat.beq (Nat.mod p.offsetBytes.toNat
                    (Nat.pow 2 (intLayout w).alignLog2)) 0)) with
            | true => rw [hC] at hS; cases hS
            | false =>
              rw [hC] at hS
              cases hM : (Mutability.beq r .mut &&
                  Nat.blt 0 (n.toNat * (intLayout w).size) &&
                  !Mutability.beq a.mutability .mut) with
              | true => rw [hM] at hS; cases hS
              | false =>
                rw [hM] at hS
                let ⟨hI, hE⟩ := of_err_ite hS
                refine stepF ?_ hE
                rw [h4.range _ _ (not_false_true hI)]
                rfl
    rw [hS']

/-! ## The iterator in its local -/

/-- The address of the allocation `it`. -/
abbrev cellPtr (it : AllocId) : PtrVal := ⟨some it, 0, .isize⟩

/-- The allocation `it` holds the state of an iterator over the `n` bytes at
`p`, which are valid for reads and writes and are elsewhere. -/
structure ByteIterV2 (m : MemoryState) (it : AllocId) (l : StructLayout)
    (c : Option Nat) (p : PtrVal) (n : UInt64) : Prop where
  ty : IterTyV2 l c
  width : p.width = .isize
  count : CountV2 n c
  fits : p.offsetBytes.toNat + n.toNat < Nat.pow 2 64
  slice : refValidInMem m .mut (.slice (.int .i8 false)) (.slicePtr p n) =
    .ok ()
  apart : p.allocId ≠ some it
  cell : ∃ a, AccV2 m true it 0 (iterSize c) 3 a ∧ a.bytes = iterBytes p n c

theorem spans_apart {it : AllocId} {k : Nat} {p : PtrVal} {n : UInt64}
    (h : p.allocId ≠ some it) :
    spansPairwiseDisjoint ((true, it, 0, k) ::
      refAccessSpans bytesRef (.slicePtr p n)) = true := by
  cases p with
  | mk a o w =>
    cases a with
    | none => rfl
    | some b =>
      have hN : Nat.beq it b = false := natBeq_false (fun hE =>
        h (congrArg some hE.symm))
      change (spanDisjoint (true, it, 0, k)
        (true, b, o.toNat, n.toNat * 1) && true && true) = true
      unfold spanDisjoint
      dsimp only
      rw [hN]
      cases Nat.beq k 0 <;> cases Nat.beq (n.toNat * 1) 0 <;> rfl

-- Private iterator layouts never denote a captured byte or buffer view.
private theorem IterTyV2.privateId {l : StructLayout} {c : Option Nat}
    (t : IterTyV2 l c) : Nat.ble l.id 4294967295 = false := by
  have range : (Nat.ble 4294967296 l.id && Nat.blt l.id 8589934592) = true := by
    cases c <;> exact t.state
  have lo := Nat.le_of_ble_eq_true (Anneal.InitLemmas.bool_and_left range)
  cases hi : Nat.ble l.id 4294967295 with
  | false => rfl
  | true =>
    exact False.elim (Nat.not_succ_le_self 4294967295
      (Nat.le_trans lo (Nat.le_of_ble_eq_true hi)))

/-- The receiver of `Iterator::next` is this local. -/
theorem ByteIterV2.receiver {m : MemoryState} {it : AllocId}
    {l : StructLayout} {c : Option Nat} {p : PtrVal} {n : UInt64}
    (h : ByteIterV2 m it l c p n) :
    Receiver (iterTy l c) m (cellPtr it) ⟨it, 0⟩ (iterVal p n c) := by
  let ⟨a, hA, hB⟩ := h.cell
  have hD := iter_decode h.ty h.width h.count
  have hLay := h.ty.layout
  have shape : l = ⟨l.id, iterSize c, l.alignLog2, iterOffsets c⟩ := by
    rw [← h.ty.size, ← h.ty.offsets]
  have hid := h.ty.privateId
  have view : isByteViewV2 (iterTy l c) = false := by
    have eq : isByteViewV2 (iterTy l c) = (Nat.ble l.id 4294967295 && true) := by
      cases c <;> rfl
    rw [eq, hid]
    rfl
  have hTake : (a.bytes.drop 0).take (iterSize c) = iterBytes p n c := by
    rw [hB]
    exact take_all (iterBytes_length p n c)
  refine ⟨?_, ⟨_, hLay, ?_⟩, ?_, ?_⟩
  · have hP : unsupportedSizedRefV2 (iterTy l c) = false := by
      have hR : isIteratorReceiverV2 (iterTy l c) =
          (isSliceIteratorState (iterTy l c) && true) := by
        cases c <;> rfl
      unfold unsupportedSizedRefV2
      rw [hR, h.ty.state, Bool.true_and, Bool.or_true]
      exact Bool.and_false _
    rw [refValidInMem_ptr_eq m .mut _ _ (by cases c <;> rfl)
      (by cases c <;> rfl)]
    unfold refPtrBody
    refine stepF (by cases c <;> rfl) ?_
    rw [hLay]
    dsimp only
    rw [hA.find, show UInt64.toNat 0 = 0 from rfl]
    dsimp only
    refine stepF (by cases c <;> rfl) (stepF hP (stepF ?_ (stepF ?_
      (stepF (by cases c <;> rfl) ?_))))
    · rw [hA.live, hA.aligned]
      unfold isInBounds
      rw [ble_of_le hA.bounds]
      rfl
    · rw [hA.mutOk rfl]
      cases Nat.blt 0 (iterSize c) <;> rfl
    · rw [hTake, hD]
      dsimp only
      rw [view]
      have loans : keyBufferLoansV2 m (iterTy l c) (iterVal p n c) = .ok [] := by
        have ordinary : isBufferViewV2 (iterTy l c) = false := by
          rw [shape]
          cases c <;> unfold isBufferViewV2 isServiceBufferV2 <;>
            dsimp only [iterTy, iterSize, iterOffsets] <;> rw [hid] <;> rfl
        unfold keyBufferLoansV2
        rw [ordinary, shape]
        cases c <;> rfl
      rw [loans, shape]
      cases c <;> rfl
  · unfold loadMutSwapEndpointV2
    dsimp only
    rw [hA.find, show UInt64.toNat 0 = 0 from rfl]
    dsimp only
    refine stepF ?_ ?_
    · rw [hA.live, hA.mutOk rfl]
      cases Nat.blt 0 (iterSize c) <;> rfl
    · have hL : loadIndirectV2 m (iterTy l c) ⟨it, 0⟩ =
          .ok (some (iterVal p n c)) := by
        unfold loadIndirectV2
        rw [hLay]
        dsimp only
        rw [hA.read, hTake]
        exact hD
      rw [hL]
  · have hS : ((match refValidInMem m .mut (.slice (.int .i8 false))
          (.slicePtr p n) with
        | .ok () => true
        | .error _ => false) && true) = true := by
      rw [h.slice]
      rfl
    cases c with
    | none => exact hS
    | some _ => exact hS
  · have hO := spans_apart (k := iterSize c) (n := n) h.apart
    have hR : refAccessSpans (.ref .mut (iterTy l c)) (.ptr (cellPtr it)) =
        [(true, it, 0, iterSize c)] := by
      have hM : refAccessSpans (.ref .mut (iterTy l c)) (.ptr (cellPtr it)) =
          match layoutOfTyV2 (iterTy l c), (some it : Option AllocId) with
          | some lay, some aid =>
            [(Mutability.beq .mut .mut, aid, UInt64.toNat 0, lay.size)]
          | _, _ => [] := by
        cases c <;> rfl
      rw [hM, hLay]
      rfl
    -- The slice in the state is not one that a reference to the state leads to.
    have hH : tyHasNestedHeapHandleV2 (.ref .mut (iterTy l c)) = false := by
      have hN : tyHasNestedHeapHandleV2 (.ref .mut (iterTy l c)) =
          (!isSliceIteratorState (iterTy l c) && true || false ||
            isCursorPosition (iterTy l c) || isCursorOption (iterTy l c) ||
            false) := by
        rw [shape]
        cases c <;> rfl
      rw [hN, h.ty.state]
      cases c <;> rfl
    have hV : valueAccessSpansList m [.ref .mut (iterTy l c), iterTy l c]
        [.ptr (cellPtr it), iterVal p n c] =
          refAccessSpans (.ref .mut (iterTy l c)) (.ptr (cellPtr it)) ++
            (refAccessSpans bytesRef (.slicePtr p n) ++ [] ++ []) := by
      unfold valueAccessSpansList tyListHasNestedHeapHandleV2
      have direct : isByteViewRefV2 (.ref .mut (iterTy l c)) = false := by
        rw [shape]
        cases c <;> unfold isByteViewRefV2 <;>
          dsimp only [iterTy, iterSize, iterOffsets, bytesRef] <;>
          unfold isByteViewV2 isServiceBufferV2 <;> dsimp only <;> rw [hid] <;> rfl
      rw [hH, List.any_cons, direct]
      cases c <;> rfl
    rw [hV, hR, List.append_nil, List.append_nil]
    exact hO

/-! ## Bytes behind references -/

/-- An aligned access of a byte. -/
theorem acc_byte {m : MemoryState} {isMut : Bool} {aid : AllocId}
    {off size : Nat} {a : Allocation}
    (h : AccV2 m isMut aid off size 0 a) {off' size' : Nat}
    (hHi : off' + size' ≤ off + size) :
    AccV2 m isMut aid off' size' 0 a :=
  ⟨h.find, h.live, h.mutOk, Nat.le_trans hHi h.bounds, aligned_byte a off'⟩

/-- A slice of initialized bytes. -/
theorem slice_of_acc {m : MemoryState} {r : Mutability} {p : PtrVal}
    {aid : AllocId} {a : Allocation} {n : UInt64}
    (hSize : n.toNat < isizeMaxBytes) (hId : p.allocId = some aid)
    (hA : AccV2 m (Mutability.beq r .mut) aid p.offsetBytes.toNat n.toNat 0 a)
    (hI : isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take n.toNat) =
      true) :
    refValidInMem m r (.slice (.int .i8 false)) (.slicePtr p n) = .ok () := by
  rw [refValidInMem_slice_int_eq]
  refine stepF rfl ?_
  rw [layout_int]
  dsimp only
  have hM : n.toNat * (intLayout .i8).size = n.toNat := Nat.mul_one _
  have hR : sliceRefRawCheck m (Mutability.beq r .mut) (intLayout .i8).size
      (intLayout .i8).alignLog2 p n = .ok (some a) := by
    unfold sliceRefRawCheck
    dsimp only
    rw [hM, hId]
    dsimp only
    rw [hA.find]
    dsimp only
    refine stepF (not_true_false (Nat.ble_eq_true_of_le hSize))
      (stepF ?_ (stepF ?_ rfl))
    · rw [hA.live, show isAligned a p.offsetBytes.toNat
        (intLayout .i8).alignLog2 = true from hA.aligned]
      unfold isInBounds
      rw [ble_of_le hA.bounds]
      rfl
    · cases hr : Mutability.beq r .mut with
      | false => rfl
      | true =>
        rw [hA.mutOk hr]
        cases Nat.blt 0 n.toNat <;> rfl
  unfold sliceFromRawPartsCheck
  rw [hR]
  dsimp only
  rw [hM, hI]
  rfl

/-- `p` refers to an initialized byte of the allocation `a`, whose id is `b`,
and may be written through if `isMut`. -/
structure ByteAtV2 (m : MemoryState) (isMut : Bool) (p : PtrVal)
    (b : AllocId) (a : Allocation) : Prop where
  id : p.allocId = some b
  width : p.width = .isize
  acc : AccV2 m isMut b p.offsetBytes.toNat 1 0 a
  init : isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take 1) = true

theorem ByteAtV2.framed {m m' : MemoryState} {isMut : Bool} {p : PtrVal}
    {b : AllocId} {a : Allocation} (h : ByteAtV2 m isMut p b a)
    {W : AllocId → Prop} (hFr : FramedV2 W m m') (hN : ¬ W b) :
    ByteAtV2 m' isMut p b a :=
  ⟨h.id, h.width, h.acc.frame (sameAt_of_framed hFr h.acc.find hN), h.init⟩

/-- Such a byte decodes to a number. -/
theorem ByteAtV2.value {m : MemoryState} {isMut : Bool} {p : PtrVal}
    {b : AllocId} {a : Allocation} (h : ByteAtV2 m isMut p b a) :
    ∃ x, x < 256 ∧ decodeValV2 profileV2TargetEndian (.int .i8 false)
      ((a.bytes.drop p.offsetBytes.toNat).take 1) =
        .ok (some (uintV .i8 x)) := by
  let ⟨_, hD, hC⟩ := decode_int (w := .i8) (s := false)
    (bs := (a.bytes.drop p.offsetBytes.toNat).take 1)
    (list_drop_take_len _ _ _ h.acc.bounds) h.init
  let ⟨x, hx, hE⟩ := byte_inv hC
  exact ⟨x, hx, by rw [hD, hE]⟩

theorem ByteAtV2.refValid {m : MemoryState} {r : Mutability} {p : PtrVal}
    {b : AllocId} {a : Allocation}
    (h : ByteAtV2 m (Mutability.beq r .mut) p b a) :
    refValidInMem m r (.int .i8 false) (.ptr p) = .ok () := by
  let ⟨x, _, hD⟩ := h.value
  rw [refValidInMem_ptr_eq m r _ p rfl rfl]
  unfold refPtrBody
  refine stepF rfl ?_
  rw [layout_int, h.id]
  dsimp only
  rw [h.acc.find]
  dsimp only
  refine stepF rfl (stepF rfl (stepF ?_ (stepF ?_ (stepF rfl ?_))))
  · rw [h.acc.live, show isAligned a p.offsetBytes.toNat
      (intLayout .i8).alignLog2 = true from h.acc.aligned]
    unfold isInBounds
    rw [show (intLayout .i8).size = 1 from rfl, ble_of_le h.acc.bounds]
    rfl
  · cases hr : Mutability.beq r .mut with
    | false => rfl
    | true => rw [h.acc.mutOk hr]; rfl
  · rw [show (intLayout .i8).size = 1 from rfl, hD]
    rfl

/-- `copy *_i` of a reference to such a byte. -/
theorem ByteAtV2.read {m : MemoryState} {isMut : Bool} {p : PtrVal}
    {b : AllocId} {a : Allocation} (h : ByteAtV2 m isMut p b a) :
    ∃ x, x < 256 ∧ ∀ {bl : List MirTy} {l : List LocalSlot} {i : LocalId}
      {r : Mutability},
      Trusted.MirSemantics.getElem? bl i = some (.ref r (.int .i8 false)) →
      Trusted.MirSemantics.getElem? l i = some (.immediate (some (.ptr p))) →
      readPlaceV2 bl l m false ⟨i, [.deref]⟩ =
        .ok (.int .i8 false, some (uintV .i8 x), l, m) := by
  let ⟨x, hx, hD⟩ := h.value
  refine ⟨x, hx, fun hTy hSlot => ?_⟩
  have hLoad : loadIndirectV2 m (.int .i8 false) ⟨b, p.offsetBytes.toNat⟩ =
      .ok (some (uintV .i8 x)) := by
    unfold loadIndirectV2
    rw [layout_int]
    dsimp only
    rw [show readBytes m ⟨b, p.offsetBytes.toNat⟩ (intLayout .i8).size
      (intLayout .i8).alignLog2 = _ from h.acc.read]
    exact hD
  unfold readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  rw [iteF false rfl, iteF (!List.isEmpty ([] : List ProjectionElem)) rfl,
    iteF (isUnsizedTy (.int .i8 false)) rfl, layout_int]
  dsimp only
  rw [h.id]
  dsimp only
  rw [hLoad]

theorem use_read {bl : List MirTy} {l : List LocalSlot} {m : MemoryState}
    {vt : List VTableDesc} {pl : Place} {x : Nat}
    (h : readPlaceV2 bl l m false pl =
      .ok (.int .i8 false, some (uintV .i8 x), l, m)) :
    evalRvalueV2 bl l m (.int .i8 false) (.use (.copy pl)) vt =
      .ok (uintV .i8 x, l, m) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [h]
  rfl

/-- Writing such a byte. -/
theorem ByteAtV2.write {m : MemoryState} {p : PtrVal} {b : AllocId}
    {a : Allocation} (h : ByteAtV2 m true p b a) {y : Nat} (hy : y < 256) :
    ∃ m' E, writeBytes m ⟨b, p.offsetBytes.toNat⟩ 0 E = .ok m' ∧
      isSliceAllInit E = true ∧ Nat.beq E.length 0 = false ∧
      ∀ locals : List LocalSlot,
        writePlaceDestV2 locals m (.deref (.int .i8 false) ⟨1, 0⟩ p)
          (.int .i8 false) (uintV .i8 y) = .ok (locals, m') := by
  let ⟨E, hE, hLen, hI⟩ := encode_int (check_byte hy)
  let ⟨m', hW⟩ := h.acc.write (hLen.trans rfl)
  refine ⟨m', E, hW, hI, by rw [hLen]; rfl, fun locals => ?_⟩
  refine writePlaceDestV2_deref_ok (check_byte hy) h.id h.acc.find h.acc.live
    (h.acc.mutOk rfl) ?_
  unfold storeIndirectV2
  rw [layout_int]
  dsimp only
  rw [hE]
  exact hW

/-- The first byte of a slice, and the others. -/
theorem slice_first {m : MemoryState} {p q : PtrVal} {n k : UInt64}
    (h : refValidInMem m .mut (.slice (.int .i8 false)) (.slicePtr p n) =
      .ok ()) (hFits : p.offsetBytes.toNat + n.toNat < Nat.pow 2 64)
    (hW : p.width = .isize) (hS : Prefix m .i8 p n 1 q k) :
    q.allocId = p.allocId ∧ q.width = p.width ∧
      q.offsetBytes.toNat = p.offsetBytes.toNat + 1 ∧
      (∃ b a, ByteAtV2 m true p b a) ∧
      refValidInMem m .mut (.slice (.int .i8 false)) (.slicePtr q k) =
        .ok () := by
  have hLen := hS.length
  cases intSlice_of_valid h with
  | empty hZ =>
    rw [hZ, Nat.add_comm] at hLen
    cases hLen
  | @alloc aid a hNZ hSize hId hA hI =>
    have hQ := hS.address
    unfold ptrAddInMem at hQ
    dsimp only at hQ
    rw [hId] at hQ
    dsimp only at hQ
    rw [hA.find] at hQ
    dsimp only at hQ
    let ⟨_, hQ⟩ := of_err_ite hQ
    let ⟨_, hQ⟩ := of_err_ite hQ
    cases hQ
    have hA' : AccV2 m true aid p.offsetBytes.toNat n.toNat 0 a := by
      have hM : n.toNat * IntWidth.i8.byteSize = n.toNat := Nat.mul_one _
      rw [hM] at hA
      exact hA
    have hI' : isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take
        n.toNat) = true := by
      have hM : n.toNat * IntWidth.i8.byteSize = n.toNat := Nat.mul_one _
      rw [hM] at hI
      exact hI
    have hSize' : n.toNat < isizeMaxBytes := by
      have hM : n.toNat * IntWidth.i8.byteSize = n.toNat := Nat.mul_one _
      rw [hM] at hSize
      exact hSize
    have hOff : (UInt64.ofNat (p.offsetBytes.toNat +
        1 * IntWidth.i8.byteSize)).toNat = p.offsetBytes.toNat + 1 :=
      ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by
        rw [← hLen]
        exact Nat.le_add_right _ _) _) hFits)
    refine ⟨hId.symm, rfl, hOff, ?_, ?_⟩
    · refine ⟨aid, a, hId, hW, acc_byte hA' (Nat.add_le_add_left ?_ _), ?_⟩
      · rw [← hLen]
        exact Nat.le_add_right _ _
      · have hT := isSliceAllInit_take 1 _ hI'
        rw [list_take_take_le _ _ _ (by
          rw [← hLen]
          exact Nat.le_add_right _ _)] at hT
        exact hT
    · refine slice_of_acc (aid := aid) (a := a) (Nat.lt_of_le_of_lt (by
          rw [← hLen]
          exact Nat.le_add_left _ _) hSize') rfl ?_ ?_
      · dsimp only
        rw [hOff]
        refine acc_byte hA' ?_
        rw [Nat.add_assoc, hLen]
        exact Nat.le_refl _
      · dsimp only
        rw [hOff]
        exact isSliceAllInit_drop_take _ _ 1 k.toNat _
          (by rw [hLen]; exact Nat.le_refl _) hI'

/-! ## One step of the iterator -/

theorem iterBytes_next (p : PtrVal) (n : UInt64) (c : Option Nat) :
    (iterBytes p n (iterNext c)).length = iterSize c := by
  cases c <;> rfl

theorem iterTy_next (l : StructLayout) (c : Option Nat) :
    iterTy l (iterNext c) = iterTy l c := by
  cases c <;> rfl

/-- What `next` yields and leaves behind when there is another item. -/
theorem yielded_inv {m : MemoryState} {l : StructLayout} {c : Option Nat}
    {p : PtrVal} {n : UInt64} {item tail : Val} (hI : CountV2 n c)
    (h : Yielded m (iterTy l c) (iterVal p n c) item tail) :
    ∃ q k, item = iterItem p c ∧ tail = iterVal q k (iterNext c) ∧
      Prefix m .i8 p n 1 q k := by
  cases c with
  | none =>
    change Yielded m (.struct_ l [.ref .mut (.slice (.int .i8 false))])
      (.tuple [.slicePtr p n]) item tail at h
    cases h with
    | iter step => exact ⟨_, _, rfl, rfl, step⟩
  | some i =>
    change Yielded m
      (.struct_ l [.ref .mut (.slice (.int .i8 false)), .int .isize false])
      (.tuple [.slicePtr p n, .scalar ⟨.isize, false, BitVec.ofNat 128 i⟩])
      item tail at h
    cases h with
    | enumerate step =>
      refine ⟨_, _, rfl, ?_, step⟩
      have hM : (BitVec.ofNat 128 i).toNat = i := Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_le hI.lt (Nat.le_of_ble_eq_true rfl))
      unfold iteratorUsize iterNext iterVal uintV
      dsimp only
      rw [hM]

theorem CountV2.next {n k : UInt64} {c : Option Nat} (h : CountV2 n c)
    (hK : 1 + k.toNat = n.toNat) : CountV2 k (iterNext c) := by
  cases c with
  | none => exact True.intro
  | some i =>
    change i + 1 + k.toNat < Nat.pow 2 64
    rw [Nat.add_assoc, hK]
    exact h

/-- The iterator is unaffected by a change of other memory. -/
theorem ByteIterV2.keeps {m m' : MemoryState} {it : AllocId}
    {l : StructLayout} {c : Option Nat} {p : PtrVal} {n : UInt64}
    (h : ByteIterV2 m it l c p n) {W : AllocId → Prop} (hK : KeepsV2 W m m')
    (hN : ∀ b, p.allocId = some b → ¬ W b) (hS : SameAt m m' it) :
    ByteIterV2 m' it l c p n :=
  let ⟨a, hA, hB⟩ := h.cell
  ⟨h.ty, h.width, h.count, h.fits, hK.slice hN h.slice, h.apart,
    a, hA.frame hS, hB⟩

theorem ByteIterV2.framed {m m' : MemoryState} {it : AllocId}
    {l : StructLayout} {c : Option Nat} {p : PtrVal} {n : UInt64}
    (h : ByteIterV2 m it l c p n) (hF : FramedV2 (fun _ => False) m m') :
    ByteIterV2 m' it l c p n :=
  let ⟨a, hA, _⟩ := h.cell
  h.keeps (KeepsV2.of_framed hF) (fun _ _ h => h)
    ((hF it a hA.find (fun h => h)).trans hA.find.symm)

/-- A write of initialized bytes elsewhere. -/
theorem ByteIterV2.wrote {m m' : MemoryState} {it : AllocId}
    {l : StructLayout} {c : Option Nat} {p : PtrVal} {n : UInt64}
    (h : ByteIterV2 m it l c p n) {place : MemPlace} {al : Nat}
    {E : List AllocByte} (hW : writeBytes m place al E = .ok m')
    (hE : isSliceAllInit E = true) (hPos : Nat.beq E.length 0 = false)
    (hN : place.allocId ≠ it) : ByteIterV2 m' it l c p n :=
  let ⟨a, hA, _⟩ := h.cell
  h.keeps (KeepsV2.of_write hW hE hPos) (fun _ _ h => h)
    (((writeBytes_inv hW).2.1 it a hA.find (fun hE => hN hE.symm)).trans
      hA.find.symm)

/-- A call of `next` with another item to come yields the reference to the
first byte, and leaves an iterator over the others. -/
theorem ByteIterV2.advance {m : MemoryState} {it : AllocId}
    {l : StructLayout} {c : Option Nat} {p : PtrVal} {n : UInt64}
    {item tail : Val} (h : ByteIterV2 m it l c p n)
    (hY : Yielded m (iterTy l c) (iterVal p n c) item tail) :
    ∃ q k m', item = iterItem p c ∧ tail = iterVal q k (iterNext c) ∧
      1 + k.toNat = n.toNat ∧
      storeIndirectV2 m (iterTy l c) ⟨it, 0⟩ tail = .ok m' ∧
      ByteIterV2 m' it l (iterNext c) q k ∧
      (∃ b a, ByteAtV2 m' true p b a ∧ b ≠ it) ∧
      FramedV2 (fun id => id = it) m m' ∧ (FreshV2 m → FreshV2 m') := by
  let ⟨q, k, hItem, hTail, hS⟩ := yielded_inv h.count hY
  let ⟨hId, hW, hOff, hFirst, hRest⟩ := slice_first h.slice h.fits h.width hS
  let ⟨a, hA, hB⟩ := h.cell
  have hQW : q.width = .isize := hW.trans h.width
  have hC := h.count.next hS.length
  have hEnc := iter_encode h.ty.next hQW hC
  let ⟨m', hWr⟩ := hA.write (bs := iterBytes q k (iterNext c))
    (iterBytes_next q k c)
  let ⟨_, hFr, hFresh, _, hNew⟩ := writeBytes_inv hWr
  let ⟨b, hFind, hLive, _, _, hAl, hAfter⟩ := hNew (by
    rw [iterBytes_next]
    cases c <;> rfl)
  have hBA : b = a := Option.some.inj (hFind.symm.trans hA.find)
  subst hBA
  have hKeep := KeepsV2.of_framed hFr
  have hNot : ∀ x, p.allocId = some x → ¬ x = it :=
    fun x hx hE => h.apart (by rw [hx, hE])
  refine ⟨q, k, m', hItem, hTail, hS.length, ?_, ?_, ?_, hFr, hFresh⟩
  · rw [iterTy_next] at hEnc
    unfold storeIndirectV2
    rw [h.ty.layout, hTail]
    dsimp only
    rw [hEnc]
    exact hWr
  · refine ⟨h.ty.next, hQW, hC, ?_, ?_, ?_, ?_⟩
    · rw [hOff, Nat.add_assoc, hS.length]
      exact h.fits
    · exact hKeep.slice (fun x hx => hNot x (hId ▸ hx)) hRest
    · rw [hId]
      exact h.apart
    · have hSz : b.bytes.length = (iterBytes q k (iterNext c)).length := by
        rw [hB, iterBytes_length, iterBytes_next]
      rw [Nat.zero_add, List.take_zero, List.nil_append, ← hSz,
        List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil] at hAfter
      refine ⟨_, ⟨hAfter, hLive, fun _ => rfl, ?_, hAl⟩, rfl⟩
      rw [Nat.zero_add]
      exact Nat.le_of_eq (iterBytes_length q k (iterNext c)).symm
  · let ⟨x, ax, hAt⟩ := hFirst
    exact ⟨x, ax, hAt.framed hFr (hNot x hAt.id), hNot x hAt.id⟩

/-! ## Making and borrowing the iterator -/

/-- The allocation that a valid slice points into exists. -/
theorem slice_found {m : MemoryState} {r : Mutability} {p : PtrVal}
    {n : UInt64} {b : AllocId}
    (h : refValidInMem m r (.slice (.int .i8 false)) (.slicePtr p n) =
      .ok ()) (hb : p.allocId = some b) :
    ∃ a, findAllocation b m.allocations = some a := by
  rw [refValidInMem_slice_int_eq] at h
  let ⟨_, h⟩ := of_err_ite h
  rw [layout_int] at h
  dsimp only at h
  unfold sliceFromRawPartsCheck sliceRefRawCheck at h
  dsimp only at h
  rw [hb] at h
  dsimp only at h
  cases hA : findAllocation b m.allocations with
  | some a => exact ⟨a, rfl⟩
  | none =>
    rw [hA] at h
    cases hT : !Nat.blt (n.toNat * (intLayout .i8).size) isizeMaxBytes with
    | true => rw [hT] at h; cases h
    | false => rw [hT] at h; cases h

/-- The first `&mut _i` of an iterator's local moves its state to a new
allocation. -/
theorem borrow_iter {m : MemoryState} {l : StructLayout} {c : Option Nat}
    {p : PtrVal} {n : UInt64} (hF : FreshV2 m) (hT : IterTyV2 l c)
    (hW : p.width = .isize) (hC : CountV2 n c)
    (hFits : p.offsetBytes.toNat + n.toNat < Nat.pow 2 64)
    (hS : refValidInMem m .mut (.slice (.int .i8 false)) (.slicePtr p n) =
      .ok ()) :
    ∃ m', ByteIterV2 m' m.nextAllocId l c p n ∧ FreshV2 m' ∧
      FramedV2 (fun _ => False) m m' ∧
      ∀ {bl : List MirTy} {locals locals' : List LocalSlot} {lid : LocalId}
        {vt : List VTableDesc},
        Trusted.MirSemantics.getElem? bl lid = some (iterTy l c) →
        Trusted.MirSemantics.getElem? locals lid =
          some (.immediate (some (iterVal p n c))) →
        Trusted.MirSemantics.setElem? locals lid
          (.indirect ⟨m.nextAllocId, 0⟩) = some locals' →
        evalRvalueV2 bl locals m (.ref .mut (iterTy l c))
          (.ref .mut ⟨lid, []⟩) vt =
            .ok (.ptr (cellPtr m.nextAllocId), locals', m') := by
  let ⟨m', a, hL, hB⟩ := borrow_local (r := .mut) hF hT.layout
    (iter_encode hT hW hC) (iterBytes_length p n c) (by
      cases c <;> exact fun h => nomatch h)
  have hIt : ByteIterV2 m' m.nextAllocId l c p n := by
    refine ⟨hT, hW, hC, hFits,
      (KeepsV2.of_framed hL.framed).slice (fun _ _ h => h) hS, fun hE => ?_,
      a, hL.acc, hL.bytes⟩
    let ⟨b, hb⟩ := slice_found hS hE
    exact Nat.lt_irrefl _ (hF _ b hb)
  exact ⟨m', hIt, hL.fresh, hL.framed, hB hIt.receiver.valid⟩

/-- Another `&mut _i` of that local. -/
theorem ByteIterV2.borrow {m : MemoryState} {it : AllocId}
    {l : StructLayout} {c : Option Nat} {p : PtrVal} {n : UInt64}
    (h : ByteIterV2 m it l c p n) {bl : List MirTy} {locals : List LocalSlot}
    {lid : LocalId} {vt : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? bl lid = some (iterTy l c))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.indirect ⟨it, 0⟩)) :
    evalRvalueV2 bl locals m (.ref .mut (iterTy l c)) (.ref .mut ⟨lid, []⟩)
      vt = .ok (.ptr (cellPtr it), locals, m) := by
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  unfold promoteLocalToMemory
  rw [hTy, hSlot]
  dsimp only
  rw [iteF (isUnsizedTy (iterTy l c)) (by cases c <;> rfl)]
  dsimp only
  rw [tyBeq, iteF (!true) rfl, show UInt64.ofNat 0 = (0 : UInt64) from rfl,
    h.receiver.valid]

theorem refs_bytes {m : MemoryState} {r : Mutability} {p : PtrVal}
    {n : UInt64}
    (hS : refValidInMem m r (.slice (.int .i8 false)) (.slicePtr p n) =
      .ok ()) :
    refsValidInMem m (.ref r (.slice (.int .i8 false))) (.slicePtr p n) =
      true := by
  change (match refValidInMem m r (.slice (.int .i8 false)) (.slicePtr p n)
    with
    | .ok () => true
    | .error _ => false) = true
  rw [hS]

/-- The state of an iterator over a valid slice is valid. -/
theorem iter_payload {m : MemoryState} {l : StructLayout} {c : Option Nat}
    {p : PtrVal} {n : UInt64}
    (hS : refValidInMem m .mut (.slice (.int .i8 false)) (.slicePtr p n) =
      .ok ()) :
    refsValidInMem m (iterTy l c) (iterVal p n c) = true ∧
      tryPayloadValidV2 m (iterTy l c) (iterVal p n c) = true := by
  have hR : refsValidInMem m (iterTy l c) (iterVal p n c) = true := by
    have hR : ((match refValidInMem m .mut (.slice (.int .i8 false))
          (.slicePtr p n) with
        | .ok () => true
        | .error _ => false) && true) = true := by
      rw [hS]
      rfl
    cases c with
    | none => exact hR
    | some _ => exact hR
  refine ⟨hR, ?_⟩
  unfold tryPayloadValidV2
  rw [hR]
  cases p with
  | mk a o w =>
    cases c <;> cases a <;> rfl

/-- `<[u8]>::iter_mut`, or `into_iter` of a `&mut [u8]`. -/
theorem make_iter {m : MemoryState} {l : StructLayout} {p : PtrVal}
    {n : UInt64} (hT : IterTyV2 l none) (hW : p.width = .isize)
    (hS : refValidInMem m .mut (.slice (.int .i8 false)) (.slicePtr p n) =
      .ok ()) :
    execCoreCallOpWithMemOutcome m .sliceIter [(bytesRef, .slicePtr p n)]
      (iterTy l none) = .ok (iterVal p n none) m := by
  change makeSliceIterator m (iterTy l none) [bytesRef] [.slicePtr p n] = _
  unfold makeSliceIterator iterTy
  dsimp only
  refine stepF ?_ (stepF ?_ rfl)
  · rw [show isSliceIteratorState (.struct_ l [bytesRef]) = true from
      hT.state, tyBeq]
    rfl
  · rw [show checkValV2 (.tuple [.slicePtr p n]) (.struct_ l [bytesRef]) =
        true from iter_check (l := l) (c := none) hW True.intro,
      show tryPayloadValidV2 m (.struct_ l [bytesRef])
        (.tuple [.slicePtr p n]) = true from
          (iter_payload (l := l) (c := none) hS).2]
    rfl

/-- `Iterator::enumerate` of that iterator. -/
theorem make_enumerate {m : MemoryState} {l k : StructLayout} {p : PtrVal}
    {n : UInt64} (hT : IterTyV2 l none) (hK : IterTyV2 k (some 0))
    (hW : p.width = .isize)
    (hS : refValidInMem m .mut (.slice (.int .i8 false)) (.slicePtr p n) =
      .ok ()) :
    execCoreCallOpWithMemOutcome m .sliceEnumerate
      [(iterTy l none, iterVal p n none)] (iterTy k (some 0)) =
        .ok (iterVal p n (some 0)) m := by
  have hC : CountV2 n (some 0) := by
    change 0 + n.toNat < _
    rw [Nat.zero_add]
    exact Anneal.InitLemmas.u64_toNat_lt n
  change (if (!(isSliceIteratorState (iterTy l none) ||
      isSharedRecordCursor (iterTy l none))) = true then
      CoreCallOutcome.fault .unsupported
    else makeSliceIterator m (iterTy k (some 0))
      [bytesRef, .int .isize false] [.slicePtr p n, iteratorUsize 0]) = _
  refine stepF ?_ ?_
  · rw [hT.state]
    rfl
  unfold makeSliceIterator iterTy
  dsimp only
  refine stepF ?_ (stepF ?_ rfl)
  · rw [show isSliceIteratorState (.struct_ k [bytesRef, .int .isize false]) =
      true from hK.state, tyBeq]
    rfl
  · rw [show checkValV2 (.tuple [.slicePtr p n, iteratorUsize 0])
        (.struct_ k [bytesRef, .int .isize false]) = true from
          iter_check (l := k) (c := some 0) hW hC,
      show tryPayloadValidV2 m (.struct_ k [bytesRef, .int .isize false])
        (.tuple [.slicePtr p n, iteratorUsize 0]) = true from
          (iter_payload (l := k) (c := some 0) hS).2]
    rfl

/-- `into_iter` of an iterator. -/
theorem into_iter {m : MemoryState} {l : StructLayout} {c : Option Nat}
    {p : PtrVal} {n : UInt64} (hT : IterTyV2 l c)
    (hS : refValidInMem m .mut (.slice (.int .i8 false)) (.slicePtr p n) =
      .ok ()) :
    execCoreCallOpWithMemOutcome m .sliceIntoIter
      [(iterTy l c, iterVal p n c)] (iterTy l c) =
        .ok (iterVal p n c) m := by
  change (if (!(isSliceIteratorState (iterTy l c) ||
      isBufferCursorV2 (iterTy l c) || isSharedRecordCursor (iterTy l c) ||
      isChildChainV2 true (iterTy l c)) ||
      !MirTy.beq (iterTy l c) (iterTy l c)) = true then
      CoreCallOutcome.fault .unsupported
    else if (!tryPayloadValidV2 m (iterTy l c) (iterVal p n c)) = true then
      .fault (iteratorFaultV2 m (iterTy l c) (iterVal p n c))
    else .ok (iterVal p n c) m) = _
  refine stepF ?_ (stepF ?_ rfl)
  · rw [hT.state, tyBeq]
    rfl
  · rw [(iter_payload hS).2]
    rfl

/-- A copy or move that checks the references in the value. -/
theorem retag_ok {bl : List MirTy} {locals locals' : List LocalSlot}
    {m m' : MemoryState} {vt : List VTableDesc} {o : Operand} {ty : MirTy}
    {v : Val}
    (hO : evalOperandToSlotV2 bl locals m o = .ok (ty, some v, locals', m'))
    (hR : refsValidInMem m' ty v = true) (hD : tyHasDynV2 ty = false) :
    evalRvalueV2 bl locals m ty (.useRetag o) vt = .ok (v, locals', m') := by
  unfold evalRvalueV2
  dsimp only
  rw [hO]
  dsimp only
  rw [tyBeq, iteF (!true) rfl, hD, hR]
  rfl

/-- `get_unchecked(i)` of a slice of bytes, for an index `i` in bounds. -/
theorem slice_get {m : MemoryState} {p : PtrVal} {n : UInt64} {i : Nat}
    (hS : refValidInMem m .shared (.slice (.int .i8 false)) (.slicePtr p n) =
      .ok ()) (hW : p.width = .isize)
    (hFits : p.offsetBytes.toNat + n.toNat < Nat.pow 2 64)
    (hI : i < n.toNat) :
    ∃ q b a, execCoreCallOpWithMemOutcome m .sliceGetUncheckedIndex
        [(.ref .shared (.slice (.int .i8 false)), .slicePtr p n),
          (.int .isize false, uintV .isize i)] (.ref .shared (.int .i8 false)) =
            .ok (.ptr q) m ∧
      ByteAtV2 m false q b a := by
  cases intSlice_of_valid hS with
  | empty hZ =>
    rw [hZ] at hI
    exact absurd hI (Nat.not_lt_zero _)
  | @alloc aid a _ hSize hId hA hInit =>
    have hM : n.toNat * IntWidth.i8.byteSize = n.toNat := Nat.mul_one _
    rw [hM] at hSize hA hInit
    have hN : i < Nat.pow 2 64 :=
      Nat.lt_trans hI (Anneal.InitLemmas.u64_toNat_lt n)
    have hIdx : (truncateBits .isize (BitVec.ofNat 128 i)).toNat = i := by
      rw [truncateBits_ofNat_of_lt .isize hN]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hN
        (Nat.le_of_ble_eq_true rfl))
    have hOff : (UInt64.ofNat (p.offsetBytes.toNat + i)).toNat =
        p.offsetBytes.toNat + i := ofNat_toNat
      (Nat.lt_trans (Nat.add_lt_add_left hI _) hFits)
    have hAdd : ptrAddInMem m 1 p i =
        .ok ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + i), p.width⟩ := by
      unfold ptrAddInMem
      dsimp only
      rw [Nat.mul_one, hId]
      dsimp only
      rw [hA.find]
      dsimp only
      refine stepF (not_true_false (ble_of_le (Nat.lt_trans hI hSize)))
        (stepF ?_ rfl)
      rw [hA.live, ble_of_le (Nat.le_trans (Nat.add_le_add_left
        (Nat.le_of_lt hI) _) hA.bounds)]
      rfl
    refine ⟨⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + i), p.width⟩,
      aid, a, ?_, hId, hW, ?_, ?_⟩
    · have hCore : execCoreCallOp m .sliceGetUncheckedIndex
          [(.ref .shared (.slice (.int .i8 false)), .slicePtr p n),
            (.int .isize false, uintV .isize i)]
          (.ref .shared (.int .i8 false)) = .ok (.ptr
            ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + i), p.width⟩) := by
        unfold execCoreCallOp
        dsimp only
        refine stepF rfl (stepF rfl ?_)
        rw [hS]
        dsimp only
        rw [hIdx]
        refine stepF (not_true_false (ble_of_le hI)) ?_
        rw [layout_int]
        dsimp only
        rw [show (intLayout .i8).size = 1 from rfl, hAdd]
      unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
        execCoreCallWithMemOutcome execAllocCoreCallInfallible
      dsimp only
      rw [hCore]
    · dsimp only
      rw [hOff]
      exact acc_byte hA (by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left hI _)
    · dsimp only
      rw [hOff]
      exact isSliceAllInit_drop_take _ _ i 1 _ hI hInit

/-! ## Slices passed to a function -/

/-- A valid slice of a caller ends below address `2^64`. -/
theorem slice_fits {body : Body} {q : Query} {r : Mutability} {p : PtrVal}
    {n : UInt64} (hV : ValidEntryArgsV2 body q)
    (hS : refValidInMem (entryMemoryWithCaller q.callerMem) r
      (.slice (.int .i8 false)) (.slicePtr p n) = .ok ()) :
    p.offsetBytes.toNat + n.toNat < Nat.pow 2 64 := by
  cases intSlice_of_valid hS with
  | empty hZ =>
    rw [hZ]
    exact Anneal.InitLemmas.u64_toNat_lt p.offsetBytes
  | alloc _ _ _ hA _ =>
    have hB := hA.bounds
    rw [show n.toNat * IntWidth.i8.byteSize = n.toNat from Nat.mul_one _]
      at hB
    exact Nat.lt_of_le_of_lt hB
      (entryMemoryWithCaller_bytes_lt q.callerMem hV.1 hA.find)

/-- `entry_ref` for a reference to a slice of bytes. -/
theorem entry_bytes {prog : Program} {id : DefId} {body : Body} {q : Query}
    {r : Mutability} {tys : List MirTy} (hV : ValidEntryArgsV2 body q)
    (hAdm : BodyStaticAdmittedV2 prog body = true)
    (hBody : Trusted.MirSemantics.getElem? prog.bodies id = some body)
    (hTys : (body.locals.drop 1).take body.argumentCount =
      .ref r (.slice (.int .i8 false)) :: tys)
    (hNoRaw : tyListHasRawPtrV2 (.ref r (.slice (.int .i8 false)) :: tys) =
      false) :
    ∃ p n rest, q.args = .slicePtr p n :: rest ∧ p.width = .isize ∧
      p.offsetBytes.toNat + n.toNat < Nat.pow 2 64 ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) r
        (.slice (.int .i8 false)) (.slicePtr p n) = .ok () ∧
      checkArgsMatchV2 rest tys = true ∧
      refsValidInMemList (entryMemoryWithCaller q.callerMem) tys rest = true ∧
      initStateV2 (entryProgForBody prog id) q = .ok (stateV2
        (frameV2 id 0 0 (initLocalsLoop body (.slicePtr p n :: rest) 0
          body.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
  have hInit := BodyCtx.initStateV2_ok_frameV2 ⟨prog, id, body⟩ hBody hAdm hV
    (by dsimp only; rw [hTys]; exact hNoRaw)
  let ⟨_, hChk, hRefs, _⟩ := hV
  rw [hTys] at hChk hRefs
  let ⟨v, rest, hQ, hC, hRest⟩ := checkArgsMatchV2_cons_iff.mp hChk
  rw [hQ] at hRefs
  dsimp only at hInit
  rw [hQ] at hInit
  have hR := refValid_of_refsValid (Anneal.InitLemmas.bool_and_left hRefs)
  let ⟨p, n, hP, hW⟩ := checkValV2_slicePtr_iff.mp hC
  subst hP
  exact ⟨p, n, rest, hQ, hW, slice_fits hV hR, hR, hRest,
    Anneal.InitLemmas.bool_and_right hRefs, hInit⟩

/-- `StorageDead` of the iterator's local. -/
theorem ByteIterV2.free {m : MemoryState} {it : AllocId} {l : StructLayout}
    {c : Option Nat} {p : PtrVal} {n : UInt64} (h : ByteIterV2 m it l c p n) :
    ∃ m', deallocateLocal m (.indirect ⟨it, 0⟩) = .ok m' := by
  let ⟨a, hA, _⟩ := h.cell
  refine ⟨{ m with allocations :=
    replaceAllocation { a with live := false } m.allocations }, ?_⟩
  unfold deallocateLocal deallocateStack
  dsimp only
  rw [hA.find]
  dsimp only
  rw [hA.live, hA.mutOk rfl]
  rfl

/-- The references that this module makes, as values of their types. -/
theorem check_cellPtr {l : StructLayout} {c : Option Nat} (it : AllocId) :
    checkValV2 (.ptr (cellPtr it)) (.ref .mut (iterTy l c)) = true := by
  cases c <;> rfl

theorem ByteAtV2.ref {m : MemoryState} {r : Mutability} {p : PtrVal}
    {b : AllocId} {a : Allocation}
    (h : ByteAtV2 m (Mutability.beq r .mut) p b a) :
    checkValV2 (.ptr p) (.ref r (.int .i8 false)) = true ∧
      refsValidInMem m (.ref r (.int .i8 false)) (.ptr p) = true := by
  refine ⟨(checkValV2_ref_sized_iff rfl rfl).mpr ⟨p, rfl, h.width⟩, ?_⟩
  change (match refValidInMem m r (.int .i8 false) (.ptr p) with
    | .ok () => true
    | .error _ => false) = true
  rw [h.refValid]

/-- What `next` returns when there is another item. -/
theorem check_item {p : PtrVal} {n : UInt64} {c : Option Nat}
    (hW : p.width = .isize) (hI : CountV2 n c) :
    checkValV2 (.optionVal (some (iterItem p c))) (.option (match c with
      | none => .ref .mut (.int .i8 false)
      | some _ => .tuple [.int .isize false, .ref .mut (.int .i8 false)])) =
        true := by
  have hC : checkValV2 (.ptr p) (.ref .mut (.int .i8 false)) = true :=
    (checkValV2_ref_sized_iff rfl rfl).mpr ⟨p, rfl, hW⟩
  cases c with
  | none => exact hC
  | some i =>
    change (checkValV2 (uintV .isize i) (.int .isize false) &&
      (checkValV2 (.ptr p) (.ref .mut (.int .i8 false)) && true)) = true
    rw [check_index hI.lt, hC]
    rfl

end Anneal.ByteIterV2

end
