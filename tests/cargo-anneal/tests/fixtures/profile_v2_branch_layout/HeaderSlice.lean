-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafHeaderSpec
import Captured
import Anneal.MirWp
import Anneal.MirWp.LeBytesBridge
import Anneal.MirSymExec.V2.Program.Arguments
import Init.Data.List.TakeDrop
import Init.Data.UInt.Lemmas

namespace Header
open Spec PageInput Captured Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

abbrev byteTy := MirTy.int .i8 false
abbrev pageTy := MirTy.ref .shared (.slice byteTy)
abbrev sizeTy := MirTy.int .isize false
abbrev pairTy := MirTy.array byteTy 2
abbrev valid (m : MemoryState) (p : PtrVal) (n : UInt64) :=
  refValidInMem m .shared (.slice byteTy) (.slicePtr p n) = .ok ()

noncomputable def slice (m : MemoryState) (p : PtrVal) (n : UInt64) :=
  execCoreCallOpWithMemOutcome m (.sliceIndexRange .shared byteTy)
    [(pageTy, .slicePtr p n), (.range sizeTy, .range 2 4)] pageTy

theorem short {m : MemoryState} {p : PtrVal} {n : UInt64}
    (hv : valid m p n) (h : ¬4 ≤ n.toNat) : slice m p n = .panicked := by
  have small : Nat.ble 4 n.toNat = false := by
    cases he : Nat.ble 4 n.toNat with
    | true => exact False.elim (h (Nat.le_of_ble_eq_true he))
    | false => rfl
  change execSliceSubsliceOutcome m .shared .shared byteTy p n 2 4 = _
  unfold execSliceSubsliceOutcome
  unfold valid at hv
  rw [hv]
  dsimp only
  rw [small]
  rfl

private theorem initialized :
    ∀ bs, isSliceAllInit bs = true → ∃ xs, initBytes? bs = some xs
  | [], _ => ⟨[], rfl⟩
  | .uninit :: _, h => by cases h
  | .init b _ :: bs, h => by
    let ⟨xs, he⟩ := initialized bs h
    refine ⟨b :: xs, ?_⟩
    rw [initBytes?, he]

private theorem peel {bs : List AllocByte} {n : Nat}
    (hi : isSliceAllInit bs = true) (hl : n + 1 ≤ bs.length) :
    ∃ x px tail, bs = .init x px :: tail ∧
      isSliceAllInit tail = true ∧ n ≤ tail.length := by
  cases bs with
  | nil => cases hl
  | cons x xs =>
    cases x with
    | uninit => cases hi
    | init b p => exact ⟨b, p, xs, rfl, hi, Nat.le_of_succ_le_succ hl⟩

-- Split just the header from the initialized caller buffer. The first
-- two bytes and the bytes after the count can have arbitrary contents.
private theorem header {bs : List AllocByte}
    (hi : isSliceAllInit bs = true) (hl : 4 ≤ bs.length) :
    ∃ xs a b pa pb, initBytes? bs = some xs ∧
      (bs.drop 2).take 2 = [.init a pa, .init b pb] ∧
      readNat 2 ((xs.map UInt8.toBitVec).drop 2) = natOfLeBytes [a, b] := by
  let ⟨x, _, xs, hx, ix, lx⟩ := peel hi hl
  let ⟨y, _, ys, hy, iy, ly⟩ := peel ix lx
  let ⟨a, pa, as, ha, ia, la⟩ := peel iy ly
  let ⟨b, pb, bs', hb, ib, _⟩ := peel ia la
  let ⟨tail, ht⟩ := initialized bs' ib
  rw [hx, hy, ha, hb]
  refine ⟨x :: y :: a :: b :: tail, a, b, pa, pb, ?_, rfl, rfl⟩
  rw [initBytes?, initBytes?, initBytes?, initBytes?, ht]

-- All pointer and read facts for the subslice follow from the original
-- slice validity. Its base need not be the start of the allocation.
theorem count_slice {cm : CallerMemory} {p : PtrVal} {n : UInt64}
    (hc : validCallerMemory cm = true) (hv : valid (entryMemoryWithCaller cm) p n)
    (room : 4 ≤ n.toNat) :
    let m := entryMemoryWithCaller cm
    ∃ sub id xs a b pa pb, sub.width = p.width ∧ sub.allocId = some id ∧
      slice m p n = .ok (.slicePtr sub 2) m ∧ valid m sub 2 ∧
      buffer cm p n = some xs ∧ readNat 2 (xs.drop 2) = natOfLeBytes [a, b] ∧
      readBytes m ⟨id, sub.offsetBytes.toNat⟩ 2 0 =
        .ok [.init a pa, .init b pb] := by
  let m := entryMemoryWithCaller cm
  have checked := sliceCheck_of_refValidInMem hv
  let ⟨_, _, empty, full⟩ := sliceFromRawPartsCheck_u8_inv checked
  cases aid : p.allocId with
  | none =>
    rw [(empty aid).2] at room
    cases room
  | some id =>
    let ⟨a, find, live, len, _, init⟩ := full id aid
    let bs := (a.bytes.drop p.offsetBytes.toNat).take n.toNat
    have bl : bs.length = n.toNat := list_drop_take_len _ _ _ len
    have read : readBytes m ⟨id, p.offsetBytes.toNat⟩ n.toNat 0 = .ok bs :=
      readBytes_ok_of_alloc find live (Nat.ble_eq_true_of_le len)
        (isAligned_zero a _)
    let ⟨xs, x, y, px, py, he, pair, count⟩ :=
      header init (Nat.le_trans room (Nat.le_of_eq bl.symm))
    have span : p.offsetBytes.toNat + 2 + 2 ≤ a.bytes.length :=
      Nat.le_trans (Nat.add_le_add_left room _) len
    have small : p.offsetBytes.toNat + 2 < Nat.pow 2 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 2) span)
        (entryMemoryWithCaller_bytes_lt cm hc find)
    let sub : PtrVal :=
      ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + 2), p.width⟩
    have check := sliceFromRawPartsCheck_u8_to_subslice 2 2
      (outMut := Mutability.beq .shared .mut) (fun h => h) checked room small
    refine ⟨sub, id, xs.map UInt8.toBitVec, x, y, px, py, rfl, aid, ?_,
      refValidInMem_of_sliceCheck check, ?_, count, ?_⟩
    · change execSliceSubsliceOutcome m .shared .shared byteTy p n 2 4 = _
      unfold execSliceSubsliceOutcome
      have ok : refValidInMem m .shared (.slice byteTy) (.slicePtr p n) =
          .ok () := hv
      rw [ite_bool_false (b := !(isSizedNoRefV2Ty byteTy || isSharedRecord byteTy &&
        Mutability.beq .shared .shared && Mutability.beq .shared .shared)) rfl,
        ite_bool_false (b := Mutability.beq .shared .shared &&
          Mutability.beq .shared .mut) rfl, ok]
      dsimp only
      rw [Nat.ble_eq_true_of_le room,
        show layoutOfTyV2 byteTy = some ⟨1, 0⟩ from rfl]
      dsimp only
      rw [ptrAddInMem_u8_of_sliceCheck 2 checked
        (Nat.le_trans (by decide : 2 ≤ 4) room)]
      rfl
    · unfold buffer
      rw [aid]
      dsimp only
      unfold m at read
      rw [read]
      dsimp only
      rw [he]
      rfl
    · dsimp only [sub]
      rw [toNat_uint64_ofNat_lt small]
      have get : readBytes m ⟨id, p.offsetBytes.toNat + 2⟩ 2 0 =
          .ok ((a.bytes.drop (p.offsetBytes.toNat + 2)).take 2) :=
        readBytes_ok_of_alloc find live (Nat.ble_eq_true_of_le span)
          (isAligned_zero a _)
      rw [List.take_drop, List.take_take, Nat.min_eq_left (show 2 + 2 ≤ n.toNat from room),
        ← List.take_drop (i := 2) (j := 2), List.drop_drop] at pair
      rw [get, pair]

abbrev pair (a b : UInt8) : Val := arrayVal [a.toBitVec, b.toBitVec]
abbrev success (a b : UInt8) := Val.adtVal 0 (.tuple [pair a b])
abbrev half (x : Nat) := Val.scalar ⟨.i16, false, BitVec.ofNat 128 x⟩

private theorem decode_byte (b : UInt8) (prov : Option AllocId) :
    decodeValV2 profileV2TargetEndian byteTy [.init b prov] =
      .ok (some (byteVal b.toBitVec)) := by
  have h := truncateBits_ofNat_of_lt .i8 (n := b.toNat) b.toBitVec.isLt
  change (match evalConstLit (.int .i8 false)
      (.scalar (BitVec.ofNat 128 b.toNat)) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = _
  unfold evalConstLit
  dsimp only
  rw [h, bne_self_eq_false]
  rfl

private theorem load {m : MemoryState} {loc : MemPlace} {a b : UInt8}
    {pa pb : Option AllocId}
    (read : readBytes m loc 2 0 = .ok [.init a pa, .init b pb]) :
    loadIndirectV2 m pairTy loc = .ok (some (pair a b)) := by
  unfold loadIndirectV2
  rw [show layoutOfTyV2 pairTy = some ⟨2, 0⟩ from rfl]
  dsimp only
  rw [read]
  change (match decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian byteTy)
      2 [.init a pa, .init b pb] with
    | .error k => Except.error k
    | .ok none => .ok none
    | .ok (some vs) => .ok (some (Val.array vs))) = _
  dsimp only [decodeFixedChunks, List.take, List.drop]
  rw [decode_byte, decode_byte]
  rfl

theorem pair_ok (a b : UInt8) : checkValV2 (pair a b) pairTy = true :=
  Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
    ⟨unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.toBitVec.isLt),
      Bool.and_eq_true_iff.mpr
        ⟨unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.toBitVec.isLt),
          rfl⟩⟩⟩

theorem array_copy {m : MemoryState} {p : PtrVal} {id : AllocId}
    {a b : UInt8} {pa pb : Option AllocId}
    (hv : valid m p 2) (hid : p.allocId = some id)
    (read : readBytes m ⟨id, p.offsetBytes.toNat⟩ 2 0 =
      .ok [.init a pa, .init b pb]) :
    execCoreCallOpWithMemOutcome m (.arrayTryFromSlice byteTy 2)
      [(pageTy, .slicePtr p 2)] ty_4 = .ok (success a b) m := by
  have check : sliceChunkPrecheckV2 m byteTy 2 p 2 = .ok 1 := by
    change (match refValidInMem m .shared (.slice byteTy) (.slicePtr p 2) with
      | .error k => Except.error k
      | .ok () => .ok 1) = _
    unfold valid at hv
    rw [hv]
  change execSliceToArrayCall m (.arrayTryFromSlice byteTy 2)
    [(pageTy, .slicePtr p 2)] ty_4 = _
  dsimp only [execSliceToArrayCall, pageTy, ty_4, ty_2, ty_3]
  have loaded := load read
  have ok := pair_ok a b
  unfold pairTy at loaded ok
  rw [check, hid]
  dsimp only
  rw [loaded]
  dsimp only
  rw [ok]
  rfl

theorem unpack (m : MemoryState) (a b : UInt8) :
    execCoreCallOpWithMemOutcome m (.resultUnwrap pairTy ty_0)
      [(ty_4, success a b)] pairTy = .ok (pair a b) m := by
  change (if !checkValV2 (pair a b) pairTy ||
      !refsValidInMem m pairTy (pair a b)
    then CoreCallOutcome.fault .undefined else .ok (pair a b) m) = _
  rw [pair_ok]
  rfl

private theorem byte_cons (x : UInt8) (vs : List Val) (xs : List UInt8)
    (tail : byteArrayVals? vs = some xs) :
    byteArrayVals? (byteVal x.toBitVec :: vs) = some (x :: xs) := by
  have wf : (ScalarVal.mk .i8 false (BitVec.ofNat 128 x.toNat)).wf = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_ofNat_of_lt .i8 (n := x.toNat) x.toBitVec.isLt, beq_self_eq_true]
  have small := toNat_bvOfNat_128 (n := x.toNat)
    (Nat.lt_of_lt_of_le x.toBitVec.isLt (intWidthModulus_le_2_128 .i8))
  unfold byteVal
  rw [UInt8.toNat_toBitVec, byteArrayVals?, wf, tail]
  dsimp only
  rw [small, UInt8.ofNat_toNat]
  rfl

theorem half_small (a b : UInt8) :
    natOfLeBytes [a, b] < intWidthModulus .i16 :=
  LeBytesBridge.natOfLeBytes_lt [a, b]

theorem decode (m : MemoryState) (a b : UInt8) :
    execCoreCallOpWithMemOutcome m (.intFromLeBytes .i16 false)
      [(pairTy, pair a b)] (.int .i16 false) =
      .ok (half (natOfLeBytes [a, b])) m := by
  have unpacked := byte_cons a _ _ (byte_cons b [] [] rfl)
  change execCoreCallOpWithMemOutcome m (.intFromLeBytes .i16 false)
      [(.array (.int .i8 false) 2,
        .array [byteVal a.toBitVec, byteVal b.toBitVec])] (.int .i16 false) = _
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntFromBytes]
  rw [unpacked]
  dsimp only [decodeUInt]
  rw [truncateBits_ofNat_of_lt .i16 (half_small a b)]
  rfl

end Header
