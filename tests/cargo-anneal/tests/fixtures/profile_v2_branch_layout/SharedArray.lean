-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedFrame
import SharedRules
import SharedOption
import ReadMir
import FieldsSpec
import PageInputSpec
import Tree
import Anneal.MirWp.LeBytesBridge
import Anneal.MirWp.V2Memory.Refs
import Anneal.MirSymExec.V2.Program.Arithmetic
import Init.Data.List.TakeDrop

namespace SharedArray
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec
open Spec PageInput

abbrev byte := MirTy.int .i8 false
abbrev refBytes := MirTy.ref .shared (.slice byte)
abbrev success (k n : Nat) := Val.adtVal 0 (.tuple [arrayVal (little k n)])

-- Keep the captured layouts as parameters so that each field width can
-- use its own Result type.
abbrev resultTy (k : Nat) (layout : AdtEnumLayout) (ok err : StructLayout) :=
  MirTy.adtEnum layout
    [.struct_ ok [.array byte k], .struct_ err [ReadMir.ty_1]]

private theorem decodeByte (b : BitVec 8) :
    decodeValV2 profileV2TargetEndian byte [.init (UInt8.ofBitVec b) none] =
      .ok (some (byteVal b)) := by
  change (match evalConstLit byte (.scalar (BitVec.ofNat 128 b.toNat)) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = _
  dsimp only [byte, evalConstLit]
  rw [truncateBits_ofNat_of_lt .i8 b.isLt, bne_self_eq_false]
  rfl

private theorem chunks (bs : Bytes) :
    decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian byte)
      bs.length (storage bs) = .ok (some (bs.map byteVal)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change decodeFixedChunks 1 _ (bs.length + 1)
      (.init (UInt8.ofBitVec b) none :: storage bs) = _
    rw [decodeFixedChunks]
    dsimp only [List.take, List.drop]
    rw [decodeByte, ih]
    rfl

private theorem uniform (bs : Bytes) :
    checkValUniformV2 (fun v => checkValV2 v byte) (bs.map byteVal) = true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    exact Bool.and_eq_true_iff.mpr
      ⟨unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt), ih⟩

theorem array_ok (k n : Nat) :
    checkValV2 (arrayVal (little k n)) (.array byte k) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_, uniform _⟩
  change Nat.beq ((little k n).map byteVal).length k = true
  rw [List.length_map, Tree.little_length, Nat.beq_refl]

variable {l : AdtEnumLayout} {ok err : StructLayout}

theorem result_ok (k n : Nat) :
    checkValV2 (success k n) (resultTy k l ok err) = true :=
  Bool.and_eq_true_iff.mpr ⟨array_ok k n, rfl⟩

theorem success_ok (n : Nat) :
    checkValV2 (success 4 n) ReadMir.ty_11 = true :=
  result_ok 4 n

variable {m : MemoryState} {k n off t : Nat} {x : Loans} {page : Bytes}
  {cm : CallerMemory}

private theorem layout (k : Nat) :
    layoutOfTyV2 (.array byte k) = some ⟨k, 0⟩ := by
  change some (LayoutData.mk (k * 1) 0) = _
  rw [Nat.mul_one]

private theorem load {loc : MemPlace}
    (read : readBytes m loc k 0 = .ok (storage (little k n))) :
    loadIndirectV2 m (.array byte k) loc =
      .ok (some (arrayVal (little k n))) := by
  unfold loadIndirectV2
  rw [layout]
  dsimp only
  rw [read]
  have dec := chunks (little k n)
  dsimp only [decodeValV2] at dec ⊢
  rw [show layoutOfTyV2 byte = some ⟨1, 0⟩ from rfl]
  dsimp only
  have len : (storage (little k n)).length = k :=
    (List.length_map _).trans (Tree.little_length _ _)
  rw [Tree.little_length] at dec
  rw [len, Nat.mul_one, Nat.beq_refl, dec]
  rfl

private theorem initialized (bs : Bytes) :
    isSliceAllInit (storage bs) = true ∧
    tbBytesHaveNoProv (storage bs) = true := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ih

abbrev pagePtr (off : Nat) : PtrVal := ⟨some 1, UInt64.ofNat off, .isize⟩

-- The same field provides the bytes for the indirect load and the
-- provenance check on the protected read.
private theorem prepare
    (find : findAllocation 1 m.allocations =
      some ⟨1, 0, .shared, storage page, true⟩)
    (field : Fields.WordAt page off k n)
    (addr : (pagePtr off).offsetBytes.toNat = off)
    (len : (UInt64.ofNat k).toNat = k) (small : k < isizeMaxBytes) :
    sliceChunkPrecheckV2 m byte k (pagePtr off) (UInt64.ofNat k) = .ok 1 ∧
    loadIndirectV2 m (.array byte k) ⟨1, (pagePtr off).offsetBytes.toNat⟩ =
      .ok (some (arrayVal (little k n))) ∧
    ∀ a, findAllocation 1 m.allocations = some a →
      tbBytesHaveNoProv
        ((a.bytes.drop (pagePtr off).offsetBytes.toNat).take k) = true := by
  let a : Allocation := ⟨1, 0, .shared, storage page, true⟩
  have room : isInBounds a off k = true := by
    change Nat.ble (off + k) (storage page).length = true
    unfold storage
    rw [List.length_map]
    exact nat_ble_true field.bound
  have data : (a.bytes.drop off).take k = storage (little k n) := by
    change ((storage page).drop off).take k = _
    unfold storage
    rw [← List.map_drop, ← List.map_take, field.bytes]
  let ⟨init, plain⟩ := initialized (little k n)
  have raw : sliceRefRawCheck m false 1 0 (pagePtr off) (UInt64.ofNat k) =
      .ok (some a) := by
    unfold sliceRefRawCheck
    dsimp only
    rw [len, Nat.mul_one, nat_blt_true small, addr, find]
    dsimp only
    rw [room, isAligned_zero]
    rfl
  have checked : refValidInMem m .shared (.slice byte)
      (.slicePtr (pagePtr off) (UInt64.ofNat k)) = .ok () := by
    apply refValidInMem_of_sliceCheck
      (v := .slicePtr (pagePtr off) (UInt64.ofNat k))
    unfold sliceFromRawPartsCheck
    dsimp only
    rw [show Mutability.beq .shared .mut = false from rfl, raw]
    dsimp only
    rw [len, Nat.mul_one, addr, data, init]
    rfl
  refine ⟨?_, load ?_, ?_⟩
  · unfold sliceChunkPrecheckV2
    rw [layout, show layoutOfTyV2 byte = some ⟨1, 0⟩ from rfl]
    dsimp only
    rw [nat_blt_true small, checked]
    rfl
  · rw [addr, readBytes_ok_of_alloc find rfl room (isAligned_zero a off), data]
  · intro b hit
    have eq : b = a := Option.some.inj (hit.symm.trans find)
    rw [eq, addr, data]
    exact plain

private theorem copy
    (len : (UInt64.ofNat k).toNat = k)
    (check : sliceChunkPrecheckV2 m byte k (pagePtr off) (UInt64.ofNat k) =
      .ok 1)
    (loaded : loadIndirectV2 m (.array byte k)
      ⟨1, (pagePtr off).offsetBytes.toNat⟩ =
        .ok (some (arrayVal (little k n)))) :
    execSliceToArrayCall m (.arrayTryFromSlice byte k)
      [(refBytes, .slicePtr (pagePtr off) (UInt64.ofNat k))]
      (resultTy k l ok err) = .ok (success k n) m := by
  dsimp only [execSliceToArrayCall, refBytes, resultTy]
  rw [Nat.beq_refl, check]
  dsimp only
  rw [len, Nat.beq_refl, loaded]
  dsimp only
  rw [array_ok]
  rfl

/-- Copy a nonempty field through its own transient shared loan. Ending the
call preserves every tag that the next accessor read could reuse. -/
theorem copyWord (valid : Valid m x) (found : Found m 1 page.length)
    (known : x.known 1 t)
    (find : findAllocation 1 m.allocations =
      some ⟨1, 0, .shared, storage page, true⟩)
    (small : page.length < isizeMaxBytes)
    (field : Fields.WordAt page off k n) (pos : 0 < k) (dst : Nat) :
    SharedSteps.Calls x m {} dst {} (.arrayTryFromSlice byte k)
      [(refBytes, .slicePtr (pagePtr off) (UInt64.ofNat k))] [TbTrace.tag t]
      (resultTy k l ok err) (success k n) .none := by
  intro st he
  subst m
  have fits : k < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left k off) field.bound) small
  have len : (UInt64.ofNat k).toNat = k :=
    toNat_uint64_ofNat_lt (Nat.lt_trans fits (by decide))
  have addr : (pagePtr off).offsetBytes.toNat = off :=
    toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right off k) field.bound)
      (Nat.lt_trans small (by decide)))
  have bound : (pagePtr off).offsetBytes.toNat + k ≤ page.length := by
    rw [addr]
    exact field.bound
  let ⟨check, loaded, clean⟩ := prepare find field addr len fits
  have size : tbPointeeSize (.slice byte) (some (UInt64.ofNat k).toNat)
      none = some k := by
    change some ((UInt64.ofNat k).toNat * 1) = _
    rw [len, Nat.mul_one]
  let ⟨y, start, validY, active⟩ :=
    SharedOption.beginCall SharedRules.shared {} (.slice byte)
      (some (UInt64.ofNat k)) valid found known (p := pagePtr off)
      rfl size bound
  let ⟨z, read, validZ, more⟩ :=
    SharedOption.readIntegerBytes SharedRules.shared validY found active.tagged
      (p := pagePtr off) rfl bound clean
  let ⟨w, finish, validW, kept, _⟩ :=
    SharedOption.endCall SharedRules.shared valid validZ found
      (active.extend more) (success k n) .none
  refine ⟨w, ?_, validW, kept⟩
  have ne : Nat.beq k 0 = false :=
    Bool.eq_false_iff.mpr fun h => Nat.ne_of_gt pos (Nat.eq_of_beq_eq_true h)
  dsimp only [Option.elim] at start
  dsimp only [execCoreCallTb, refBytes, byte]
  rw [start]
  dsimp only
  rw [len, Nat.beq_refl, ne, ite_bool_true (b := true && !false) rfl,
    show IntWidth.i8.byteSize = 1 from rfl, Nat.mul_one, read]
  dsimp only
  rw [show (z.apply st).mem = st.mem from rfl, copy len check loaded]
  exact finish

theorem arrayTryFromSlice (valid : Valid m x) (found : Found m 1 page.length)
    (known : x.known 1 t) (mem : m = entryMemoryWithCaller cm)
    (find : findAllocation 1 cm.allocations =
      some ⟨1, 0, .shared, storage page, true⟩)
    (small : page.length < 9223372036854775808)
    (field : Fields.WordAt page off 4 n) (dst : Nat) :
    SharedSteps.Calls x m {} dst {} (.arrayTryFromSlice byte 4)
      [(refBytes, .slicePtr (pagePtr off) 4)] [TbTrace.tag t]
      ReadMir.ty_11 (success 4 n) .none := by
  subst m
  exact copyWord valid found known find small field (by decide) dst

private theorem plain (m : MemoryState) (bs : Bytes) :
    refsValidInMemArray m byte (bs.map byteVal) = true := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact ih

-- The owned bytes contain no references. Both remaining calls keep the
-- whole Tree Borrows state unchanged, including tags and protectors.
theorem unwrapWord (s : StateTb) (dst k n : Nat) :
    execCoreCallTb {} dst {} s (.resultUnwrap (.array byte k) ReadMir.ty_1)
      [(resultTy k l ok err, success k n)] [.none] (.array byte k) [] =
      (.ok (arrayVal (little k n)) s.mem, .none, s) := by
  have eq : MirTy.beq (.array byte k) (.array byte k) = true := by
    change (Nat.beq k k && true) = true
    rw [Nat.beq_refl]
    rfl
  have refs : refsValidInMem s.mem (.array byte k)
      (arrayVal (little k n)) = true := plain _ _
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, resultTy, success]
  simp only [adtResultShapeV2, eq, array_ok, refs]
  rfl

theorem resultUnwrap (s : StateTb) (dst n : Nat) :
    execCoreCallTb {} dst {} s (.resultUnwrap (.array byte 4) ReadMir.ty_1)
      [(ReadMir.ty_11, success 4 n)] [.none] (.array byte 4) [] =
      (.ok (arrayVal (little 4 n)) s.mem, .none, s) :=
  unwrapWord s dst 4 n

-- The integer decoder checks each MIR scalar before reconstructing the
-- little-endian bytes used by the page encoder.
private theorem littleBytes (k n : Nat) :
    byteArrayVals? ((little k n).map byteVal) = some (leBytesOfNat k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    let b := BitVec.ofNat 8 n
    have wf : (ScalarVal.mk .i8 false (BitVec.ofNat 128 b.toNat)).wf =
        true := by
      dsimp only [ScalarVal.wf]
      rw [truncateBits_ofNat_of_lt .i8 b.isLt, beq_self_eq_true]
    rw [little, List.map_cons, byteVal, byteArrayVals?, wf, ih]
    dsimp only
    rw [toNat_bvOfNat_128 (Nat.lt_of_lt_of_le b.isLt
      (intWidthModulus_le_2_128 .i8))]
    rfl

private theorem fitsWidth (w : IntWidth) (h : n < 256 ^ w.byteSize) :
    n < intWidthModulus w := by
  cases w <;> exact h

theorem int_ok (w : IntWidth) (fits : n < 256 ^ w.byteSize) :
    checkValV2 (.scalar ⟨w, false, BitVec.ofNat 128 n⟩) (.int w false) = true :=
  unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (fitsWidth w fits))

theorem intFromLeBytes (s : StateTb) (dst : Nat) (w : IntWidth)
    (fits : n < 256 ^ w.byteSize) :
    execCoreCallTb {} dst {} s (.intFromLeBytes w false)
      [(.array byte w.byteSize, arrayVal (little w.byteSize n))] [.none]
      (.int w false) [] =
      (.ok (.scalar ⟨w, false, BitVec.ofNat 128 n⟩) s.mem, .none, s) := by
  have eq : MirTy.beq (.int w false) (.int w false) = true := by
    cases w <;> rfl
  have small := fitsWidth w fits
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreCallOp, execIntFromBytes, byte, arrayVal]
  rw [List.length_map, Tree.little_length, Nat.beq_refl, eq, littleBytes]
  dsimp only [decodeUInt]
  rw [LeBytesBridge.natOfLeBytes_leBytesOfNat,
    LeBytesBridge.two_pow_eight_mul_byteSize, nat_mod_eq_of_lt small,
    truncateBits_ofNat_of_lt w small]
  rfl

end SharedArray
