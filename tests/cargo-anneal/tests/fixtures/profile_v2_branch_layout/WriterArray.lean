-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterLive
import WriterBytes
import SharedArray
import WriterSpillValues
import Anneal.MirSymExec.V2.Program.Conversion

namespace WriterArray
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open SharedHeap (Found)
open Spec PageInput WriterHeap
open Anneal.MirSymExec.V2.ProgramExec (try_unsigned unsigned scalarResult)
open Anneal.InitLemmas
open SharedUse (usize)
open WriterEntry (byte slice)
open WriterSpill (pointer)

abbrev u32 (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩
abbrev success (n : Nat) := Val.adtVal 0 (.tuple [u32 n])

-- The TryFrom error identities and result layouts come from each capture.
-- Only the discriminant representation of the integer error matters here.
private abbrev reason (id : Nat) : EnumTy :=
  ⟨id, .isize, true, .scalar .i8 false, [0, 1, 2, 3, 4, 5]⟩

private theorem admitted (id : Nat) : enumAdmitted (reason id) = true := by
  change enumAdmitted (reason 0) = true
  rfl

private abbrev errorTy (c id : Nat) :=
  MirTy.struct_ ⟨c, 1, 0, [0]⟩ [.enum (reason id)]

private abbrev resultTy (l : AdtEnumLayout) (a b : StructLayout) (c id : Nat) :=
  MirTy.adtEnum l [.struct_ a [.int .i32 false], .struct_ b [errorTy c id]]

variable {n eid : Nat} {l : AdtEnumLayout} {a b : StructLayout} {c : Nat}

theorem u32_ok (small : n < 4294967296) :
    checkValV2 (u32 n) (.int .i32 false) = true :=
  SharedArray.int_ok .i32 small

theorem success_ok (small : n < 4294967296) :
    checkValV2 (success n) (resultTy l a b c eid) = true :=
  Bool.and_eq_true_iff.mpr ⟨u32_ok small, rfl⟩

theorem array_ok (n : Nat) :
    checkValV2 (arrayVal (little 4 n)) (.array byte 4) = true :=
  SharedArray.array_ok 4 n

private theorem bits (small : n < 4294967296) :
    (BitVec.ofNat 128 n).toNat = n :=
  bv_toNat_ofNat_of_lt (Nat.lt_trans small (by decide))

-- The count and the absolute endpoints use different integer widths.
-- In each case the bound selects Ok and rules out truncation.
abbrev half (n : Nat) : Val := .scalar ⟨.i16, false, BitVec.ofNat 128 n⟩

private theorem narrow (s : StateTb) (dst : Nat) (w : IntWidth)
    (smaller : intWidthModulus w ≤ intWidthModulus .isize)
    (cast : intTryFromPairAdmitted .isize false w false = true)
    (small : n < intWidthModulus w) :
    execCoreCallTb {} dst {} s (.intTryFrom .isize false w false)
      [(usize, word n)] [.none]
      (.adtEnum l [.struct_ a [.int w false], .struct_ b [errorTy c eid]]) [] =
      (.ok (.adtVal 0 (.tuple [unsigned w (BitVec.ofNat 128 n)]))
        s.mem, .none, s) := by
  have fits : (BitVec.ofNat 128 n).toNat < intWidthModulus w :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) small
  have wide := Nat.lt_of_lt_of_le fits smaller
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome]
  unfold errorTy
  rw [show word n = unsigned .isize (BitVec.ofNat 128 n) from rfl,
    try_unsigned wide cast (admitted eid) ?_ (decide_eq_true fits)]
  · change (CoreCallOutcome.ok (.adtVal 0
      (.tuple [scalarResult w (BitVec.ofNat 128 n).toNat])) s.mem,
      TbTagVal.none, s) = _
    rw [bv_toNat_ofNat_of_lt (Nat.lt_of_lt_of_le small
      (intWidthModulus_le_2_128 w)), scalarResult, Nat.mod_eq_of_lt small]
    rfl
  · rfl

theorem count (s : StateTb) (dst : Nat) (small : n < 65536) :
    execCoreCallTb {} dst {} s (.intTryFrom .isize false .i16 false)
      [(usize, word n)] [.none] (.adtEnum l
        [.struct_ a [.int .i16 false], .struct_ b [errorTy c eid]]) [] =
      (.ok (.adtVal 0 (.tuple [half n])) s.mem, .none, s) :=
  narrow s dst .i16 (by decide) rfl small

theorem intTryFrom (s : StateTb) (dst : Nat) (small : n < 4294967296) :
    execCoreCallTb {} dst {} s (.intTryFrom .isize false .i32 false)
      [(usize, word n)] [.none] (resultTy l a b c eid) [] =
      (.ok (success n) s.mem, .none, s) :=
  narrow s dst .i32 (by decide) rfl small

theorem resultUnwrap (s : StateTb) (dst : Nat) (small : n < 4294967296) :
    execCoreCallTb {} dst {} s (.resultUnwrap (.int .i32 false) (errorTy c eid))
      [(resultTy l a b c eid, success n)] [.none] (.int .i32 false) [] =
      (.ok (u32 n) s.mem, .none, s) := by
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, resultTy, success]
  have valid : isSupportedV2DataTy (errorTy c eid) = true := by
    change isSupportedV2DataTy (errorTy 0 0) = true
    rfl
  simp only [adtResultShapeV2, mirTy_beq_refl, u32_ok small, valid]
  rfl

private theorem littleBytes (k n : Nat) :
    (leBytesOfNat k n).map (fun b =>
      Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) =
      (little k n).map byteVal := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [leBytesOfNat, little, List.map_cons, List.map_cons,
      u8_toNat_ofNat_of_lt (nat_mod_lt _ (by decide)), ih]
    rfl

theorem intToLeBytes (s : StateTb) (dst : Nat) (small : n < 4294967296) :
    execCoreCallTb {} dst {} s (.intToLeBytes .i32 false)
      [(.int .i32 false, u32 n)] [.none] (.array byte 4) [] =
      (.ok (arrayVal (little 4 n)) s.mem, .none, s) := by
  have well : (ScalarVal.mk .i32 false (BitVec.ofNat 128 n)).wf = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_ofNat_of_lt .i32 small, beq_self_eq_true]
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntToBytes, u32]
  rw [well, bits small]
  dsimp only [encodeUInt]
  rw [littleBytes]
  rfl

theorem countBytes (s : StateTb) (dst : Nat) (small : n < 65536) :
    execCoreCallTb {} dst {} s (.intToLeBytes .i16 false)
      [(.int .i16 false, half n)] [.none] (.array byte 2) [] =
      (.ok (arrayVal (little 2 n)) s.mem, .none, s) := by
  have well : (ScalarVal.mk .i16 false (BitVec.ofNat 128 n)).wf = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_ofNat_of_lt .i16 small, beq_self_eq_true]
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntToBytes, half]
  rw [well, bits (Nat.lt_trans small (by decide))]
  dsimp only [encodeUInt]
  rw [littleBytes]
  rfl

variable {m : MemoryState} {x : Heap} {id t i dst k : Nat} {bs : Bytes}
  {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags}

-- Each byte leaves the ownership walk's list of visited allocations intact.
private theorem owned (m : MemoryState) (id : Nat) (length : bs.length = k) :
    recOwnedValidFromV2 m false [id] (.array byte k) (arrayVal bs) =
      .ok () := by
  subst k
  let walk := recOwnedValidAtV2 m false (m.allocations.length + 2)
  -- Expose only the array case so the proof term stays small.
  change (match (if !Nat.beq (bs.map byteVal).length bs.length then
      Except.error FaultKind.undefined
    else recAllValsV2 (fun vis v => walk vis byte v) [id] (bs.map byteVal)) with
    | .ok _ => Except.ok ()
    | .error e => .error e) = _
  rw [List.length_map, Nat.beq_refl]
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact ih

-- The array layout and the slice metadata describe the same range.
-- From the same starting heap, either representation produces the same
-- shared loan. The writers only use nonempty arrays.
private theorem checkedBorrow {st : StateTb}
    (valid : Valid st.mem x) (reader : (x.path id).reader t)
    (found : findAllocation id st.mem.allocations =
      some ⟨id, 0, .mut, storage bs, true⟩)
    (length : bs.length = k) (_positive : 0 < k) (small : k < 2 ^ 63) :
    refValidInMemTb (x.apply st).mem .shared (.array byte k)
        (.ptr (pointer id)) {} none [] = .ok () ∧
      ∃ y, tbReborrowVal (x.apply st) none .default_ false
          (.ref .shared (.array byte k)) (.ptr (pointer id)) (tag t)
          {} none [] = .ok (y.apply st, tag x.next) ∧
        tbReborrowVal (x.apply st) none .default_ false (slice .shared)
          (.slicePtr (pointer id) (UInt64.ofNat k)) (tag t) {} none [] =
            .ok (y.apply st, tag x.next) ∧
        Valid st.mem y ∧ Preserves x y ∧ (y.path id).reader x.next := by
  have size : (storage bs).length = k := (List.length_map _).trans length
  have alloc : Found st.mem id k :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans found, rfl, size⟩
  let ⟨y, step, ok, more, fresh⟩ :=
    WriterHeap.borrow (ptr := pointer id) (len := k) rules valid alloc
      (.inr reader) rfl (Nat.le_of_eq (Nat.zero_add k))
  refine ⟨?_, y, ?_, ?_, ok, more, fresh⟩
  · change (match findAllocation id st.mem.allocations with
      | none => Except.error (spanFaultV2 none 0 (k * 1))
      | some a =>
        if !a.live || !isInBounds a 0 (k * 1) || !isAligned a 0 0 then
          .error (spanFaultV2 (some a) 0 (k * 1))
        else tbDecodeOwnedValid st.mem false [id] (.array byte k)
          ((a.bytes.drop 0).take (k * 1))) = .ok ()
    have room : isInBounds ⟨id, 0, .mut, storage bs, true⟩ 0 k = true :=
      Nat.ble_eq_true_of_le (Nat.le_of_eq ((Nat.zero_add k).trans size.symm))
    rw [Nat.mul_one, found]
    dsimp only
    rw [room]
    change tbDecodeOwnedValid st.mem false [id] (.array byte k)
      ((storage bs).take k) = _
    rw [List.take_of_length_le (Nat.le_of_eq size), tbDecodeOwnedValid,
      (WriterSpill.arrayField length).decoded]
    exact owned st.mem id length
  · change tbReborrowOnePtr (x.apply st) none .default_ false .shared false
      (pointer id) (tag t) {} (k * 1) = _
    rw [Nat.mul_one, step]
  · change tbReborrowOnePtr (x.apply st) none .default_ false .shared false
      (pointer id) (tag t) {} ((UInt64.ofNat k).toNat * 1) = _
    rw [toNat_uint64_ofNat_lt (Nat.lt_trans small (by decide)),
      Nat.mul_one, step]

theorem refDeref (valid : Valid m x) (reader : (x.path id).reader t)
    (found : findAllocation id m.allocations =
      some ⟨id, 0, .mut, storage bs, true⟩)
    (length : bs.length = k) (positive : 0 < k) (small : k < 2 ^ 63)
    (ty : Trusted.MirSemantics.getElem? tys i =
      some (.ref .shared (.array byte k)))
    (val : Trusted.MirSemantics.getElem? ls i =
      some (slot (.ptr (pointer id))))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t)) :
    WriterSteps.Reads x m {} dst tys ls ts (.ref .shared (.array byte k))
      (.ref .shared ⟨i, [.deref]⟩) (.ptr (pointer id)) (tag x.next)
      (fun y => (y.path id).reader x.next) := by
  intro st eq
  subst m
  let ⟨good, y, retag, _, ok, more, fresh⟩ :=
    checkedBorrow valid reader found length positive small
  refine ⟨y, ?_, ok, more, fresh⟩
  change evalRefRvalueTb {} dst tys ls ts (x.apply st)
    (.ref .shared (.array byte k)) .shared ⟨i, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb, lookupLocalFacts, lookupPointeeSize]
  rw [ty, val, tv]
  dsimp only [slot, readSlotValTb, Option.getD]
  rw [mirTy_beq_refl, good, retag]
  rfl

-- The cast moves the thin pointer out of its local. Its slice metadata
-- must describe exactly the same range as the array layout.
theorem unsize (valid : Valid m x) (reader : (x.path id).reader t)
    (found : findAllocation id m.allocations =
      some ⟨id, 0, .mut, storage bs, true⟩)
    (length : bs.length = k) (positive : 0 < k) (small : k < 2 ^ 63)
    (ty : Trusted.MirSemantics.getElem? tys i =
      some (.ref .shared (.array byte k)))
    (val : Trusted.MirSemantics.getElem? ls i =
      some (slot (.ptr (pointer id))))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t))
    (st : StateTb) (eq : st.mem = m) :
    ∃ y, evalRvalueTb {} (some dst) tys ls ts (x.apply st) (slice .shared)
        (.cast .unsize (.move ⟨i, []⟩) (slice .shared)) [] =
        .ok (.slicePtr (pointer id) (UInt64.ofNat k), tag x.next,
          ls.set i (.immediate none), ts.set i .none, y.apply st) ∧
      Valid m y ∧ Preserves x y ∧ (y.path id).reader x.next := by
  subst m
  let ⟨good, y, _, retag, ok, more, fresh⟩ :=
    checkedBorrow valid reader found length positive small
  have fits : k < Nat.pow 2 64 := Nat.lt_trans small (by decide)
  have view : refValidInMemTb (x.apply st).mem .shared (.slice byte)
      (.slicePtr (pointer id) (UInt64.ofNat k)) {} none [] = .ok () :=
    WriterBytes.sliceRef (req := .shared) found (fun _ => rfl)
      (Nat.le_of_eq ((Nat.zero_add k).trans length.symm)) (length.symm ▸ small)
  refine ⟨y, ?_, ok, more, fresh⟩
  dsimp only [evalRvalueTb]
  rw [TbTrace.moved ty rfl val tv]
  dsimp only [slice, lookupLocalFacts, lookupPointeeSize]
  simp only [blt_true_of_lt fits]
  rw [good, view, retag]
  rfl

end WriterArray
