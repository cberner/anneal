-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteMemory
import Captured
import Anneal.MirSymExec.V2.Program.Conversion
import Anneal.MirSymExec.V2.Program.Contract

namespace Write
open Trusted.MirAst Trusted.MirSemantics Spec PageInput Captured
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

abbrev countTy := MirTy.int .i16 false
abbrev half (n : Nat) := Val.scalar ⟨.i16, false, BitVec.ofNat 128 n⟩
abbrev success (n : Nat) := Val.adtVal 0 (.tuple [half n])
def failure : Val :=
  match ty_0 with
  | .enum e => .adtVal 1 (.tuple [.tuple [.enumVal e 2]])
  | _ => .unit

theorem half_ok {n : Nat} (h : n < 65536) :
    checkValV2 (half n) countTy = true :=
  unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) h)

theorem success_ok {n : Nat} (h : n < 65536) :
    checkValV2 (success n) ty_5 = true :=
  Bool.and_eq_true_iff.mpr ⟨half_ok h, rfl⟩

theorem narrow (m : MemoryState) {x : BitVec 128}
    (bound : x.toNat < intWidthModulus .isize) :
    execCoreCallOpWithMemOutcome m (.intTryFrom .isize false .i16 false)
      [(sizeTy, unsigned .isize x)] ty_5 =
      .ok (if x.toNat < 65536 then success x.toNat else failure) m := by
  have eq : execCoreCallOpWithMemOutcome m
      (.intTryFrom .isize false .i16 false) [(sizeTy, unsigned .isize x)] ty_5 =
      _ :=
    try_unsigned bound rfl rfl rfl rfl
  rw [eq, show intWidthModulus .i16 = 65536 from rfl]
  by_cases h : x.toNat < 65536
  · rw [decide_eq_true h, ite_eq_left h]
    dsimp only [narrowResult, scalarResult]
    rw [Nat.mod_eq_of_lt (show x.toNat < intWidthModulus .i16 from h)]
    rfl
  · rw [decide_eq_false h, ite_eq_right h]
    rfl

theorem unwrap_ok (m : MemoryState) {n : Nat} (h : n < 65536) :
    execCoreCallOpWithMemOutcome m (.resultUnwrap countTy ty_1)
      [(ty_5, success n)] countTy = .ok (half n) m := by
  change (if !checkValV2 (half n) countTy || !true then
      CoreCallOutcome.fault .undefined else .ok (half n) m) = _
  rw [half_ok h]
  rfl

theorem unwrap_bad (m : MemoryState) :
    execCoreCallOpWithMemOutcome m (.resultUnwrap countTy ty_1)
      [(ty_5, failure)] countTy = .panicked := rfl

theorem encode (m : MemoryState) {n : Nat} (h : n < 65536) :
    execCoreCallOpWithMemOutcome m (.intToLeBytes .i16 false)
      [(countTy, half n)] pairTy = .ok (arrayVal (little 2 n)) m := by
  have hw : (ScalarVal.mk .i16 false (BitVec.ofNat 128 n)).wf = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_ofNat_of_lt .i16 h, beq_self_eq_true]
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntToBytes, countTy, pairTy, byteTy, half]
  rw [hw]
  rw [toNat_bvOfNat_128 (Nat.lt_of_lt_of_le h (intWidthModulus_le_2_128 .i16))]
  change CoreCallOutcome.ok (.array
    ([UInt8.ofNat (n % 256), UInt8.ofNat (Nat.div n 256 % 256)].map
      fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) m = _
  rw [show UInt8.ofNat (n % 256) = UInt8.ofNat n from UInt8.ofNat_mod_size,
    show UInt8.ofNat (Nat.div n 256 % 256) = UInt8.ofNat (Nat.div n 256)
      from UInt8.ofNat_mod_size]
  rfl

theorem byte_ok (x : BitVec 8) : checkValV2 (byteVal x) byteTy = true :=
  unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)

theorem pair_ok (x y : BitVec 8) :
    checkValV2 (arrayVal [x, y]) pairTy = true :=
  Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
    ⟨byte_ok x, Bool.and_eq_true_iff.mpr ⟨byte_ok y, rfl⟩⟩⟩

theorem encode_byte (x : BitVec 8) :
    encodeValV2 profileV2TargetEndian byteTy (byteVal x) =
      .ok [.init (UInt8.ofBitVec x) none] := by
  change (if !checkValV2 (byteVal x) byteTy then Except.error FaultKind.unsupported
    else encodeVal profileV2TargetEndian byteTy (byteVal x)) = _
  rw [byte_ok]
  have check : checkVal (byteVal x) byteTy = true := byte_ok x
  unfold encodeVal
  rw [check]
  change Except.ok [AllocByte.init (UInt8.ofNat
    ((BitVec.ofNat 128 x.toNat).toNat % 256)) none] = _
  rw [toNat_bvOfNat_128 (Nat.lt_of_lt_of_le x.isLt (intWidthModulus_le_2_128 .i8)),
    Nat.mod_eq_of_lt x.isLt, show UInt8.ofNat x.toNat = UInt8.ofBitVec x from
      UInt8.ofNat_toNat (x := UInt8.ofBitVec x)]

private theorem decode_byte (x : BitVec 8) :
    decodeValV2 profileV2TargetEndian byteTy [.init (UInt8.ofBitVec x) none] =
      .ok (some (byteVal x)) := by
  change (match evalConstLit (.int .i8 false)
      (.scalar (BitVec.ofNat 128 x.toNat)) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = _
  unfold evalConstLit
  dsimp only
  rw [truncateBits_ofNat_of_lt .i8 x.isLt, bne_self_eq_false]
  rfl

abbrev pairLayout : LayoutData := ⟨2, 0⟩

theorem store_pair (x y : BitVec 8) :
    encodeValV2 profileV2TargetEndian pairTy (arrayVal [x, y]) =
      .ok (storage [x, y]) := by
  change (if !checkValV2 (arrayVal [x, y]) pairTy then
    Except.error FaultKind.unsupported
    else encodeValListWith (encodeValV2 profileV2TargetEndian byteTy)
      [byteVal x, byteVal y]) = _
  rw [pair_ok]
  change encodeValListWith (encodeValV2 profileV2TargetEndian byteTy)
    [byteVal x, byteVal y] = _
  dsimp only [encodeValListWith]
  rw [encode_byte, encode_byte]
  rfl

theorem pair_round (x y : BitVec 8) :
    RoundTrip pairTy (arrayVal [x, y]) pairLayout := by
  refine ⟨rfl, rfl, _, store_pair x y, rfl, ?_⟩
  change (match decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian byteTy)
      2 [.init (UInt8.ofBitVec x) none, .init (UInt8.ofBitVec y) none] with
    | .error k => Except.error k
    | .ok none => .ok none
    | .ok (some vs) => .ok (some (Val.array vs))) = _
  dsimp only [decodeFixedChunks, List.take, List.drop]
  rw [decode_byte, decode_byte]
  rfl

end Write
