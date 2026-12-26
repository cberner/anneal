-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafSlice
import SharedArray
import WriterSpillValues
import Anneal.MirSymExec.V2.Program.Conversion

namespace WriterArray
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open LeafMir Spec PageInput WriterHeap
open Anneal.MirSymExec.V2.ProgramExec (try_unsigned unsigned scalarResult)
open Anneal.InitLemmas
open SharedUse (usize)
open WriterEntry (byte slice)
open WriterSpill (pointer)

abbrev u32 (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩
abbrev success (n : Nat) := Val.adtVal 0 (.tuple [u32 n])

variable {n : Nat}

theorem u32_ok (small : n < 4294967296) :
    checkValV2 (u32 n) (.int .i32 false) = true :=
  SharedArray.int_ok .i32 small

theorem success_ok (small : n < 4294967296) :
    checkValV2 (success n) ty_8 = true :=
  Bool.and_eq_true_iff.mpr ⟨u32_ok small, rfl⟩

theorem array_ok (n : Nat) :
    checkValV2 (arrayVal (little 4 n)) (.array byte 4) = true :=
  SharedArray.array_ok 4 n

private theorem bits (small : n < 4294967296) :
    (BitVec.ofNat 128 n).toNat = n :=
  bv_toNat_ofNat_of_lt (Nat.lt_trans small (by decide))

-- The key and value tables both store absolute endpoints. The bound
-- on the endpoint selects Ok and rules out truncation of the payload.
theorem intTryFrom (s : StateTb) (dst : Nat) (small : n < 4294967296) :
    execCoreCallTb {} dst {} s (.intTryFrom .isize false .i32 false)
      [(usize, word n)] [.none] ty_8 [] =
      (.ok (success n) s.mem, .none, s) := by
  have fits : (BitVec.ofNat 128 n).toNat < intWidthModulus .i32 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) small
  have wide : (BitVec.ofNat 128 n).toNat < intWidthModulus .isize :=
    Nat.lt_trans fits (by decide)
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome]
  unfold ty_8 ty_6 ty_7 ty_1 ty_0
  rw [show word n = unsigned .isize (BitVec.ofNat 128 n) from rfl,
    try_unsigned wide rfl ?_ ?_ (decide_eq_true fits)]
  · change (CoreCallOutcome.ok (.adtVal 0
      (.tuple [scalarResult .i32 (BitVec.ofNat 128 n).toNat])) s.mem,
      TbTagVal.none, s) = _
    rw [bits small, scalarResult,
      Nat.mod_eq_of_lt (show n < intWidthModulus .i32 from small)]
  · rfl
  · rfl

theorem resultUnwrap (s : StateTb) (dst : Nat) (small : n < 4294967296) :
    execCoreCallTb {} dst {} s (.resultUnwrap (.int .i32 false) ty_1)
      [(ty_8, success n)] [.none] (.int .i32 false) [] =
      (.ok (u32 n) s.mem, .none, s) := by
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, ty_8, success]
  simp only [adtResultShapeV2, u32_ok small]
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

variable {m : MemoryState} {x : Heap} {id t i dst : Nat} {bs : Bytes}
  {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags}

-- Each element is a byte, so the ownership walk leaves its visited
-- allocations unchanged. Expose the four elements for kernel reduction.
private theorem owned (m : MemoryState) (id : Nat) (len : bs.length = 4) :
    recOwnedValidFromV2 m false [id] (.array byte 4) (arrayVal bs) =
      .ok () := by
  match bs with
  | [_, _, _, _] => rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases len

-- Both the reborrow and the cast check the spilled array and borrow its
-- four bytes. Neither operation changes any of the bytes in memory.
private theorem checkedBorrow {st : StateTb}
    (valid : Valid st.mem x) (reader : (x.path id).reader t)
    (found : findAllocation id st.mem.allocations =
      some ⟨id, 0, .mut, storage bs, true⟩)
    (len : bs.length = 4) :
    refValidInMemTb (x.apply st).mem .shared (.array byte 4)
        (.ptr (pointer id)) {} none [] = .ok () ∧
      ∃ y, tbReborrowOnePtr (x.apply st) none .default_ false .shared false
          (pointer id) (tag t) {} 4 = .ok (y.apply st, tag x.next) ∧
        Valid st.mem y ∧ Preserves x y ∧ (y.path id).reader x.next := by
  have size : (storage bs).length = 4 := (List.length_map _).trans len
  have alloc : SharedHeap.Found st.mem id 4 :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans found, rfl, size⟩
  refine ⟨?_, WriterHeap.borrow rules valid alloc (.inr reader) rfl
    (Nat.le_refl 4)⟩
  change (match findAllocation id st.mem.allocations with
    | none => Except.error FaultKind.undefined
    | some a =>
      if !a.live || !isInBounds a 0 4 || !isAligned a 0 0 then .error .undefined
      else tbDecodeOwnedValid st.mem false [id] (.array byte 4)
        ((a.bytes.drop 0).take 4)) = .ok ()
  have room : isInBounds ⟨id, 0, .mut, storage bs, true⟩ 0 4 = true :=
    Nat.ble_eq_true_of_le (Nat.le_of_eq size.symm)
  rw [found]
  dsimp only
  rw [room]
  change tbDecodeOwnedValid st.mem false [id] (.array byte 4)
    ((storage bs).take 4) = _
  rw [List.take_of_length_le (Nat.le_of_eq size), tbDecodeOwnedValid,
    (WriterSpill.arrayField len).decoded]
  exact owned st.mem id len

theorem refDeref (valid : Valid m x) (reader : (x.path id).reader t)
    (found : findAllocation id m.allocations =
      some ⟨id, 0, .mut, storage bs, true⟩)
    (len : bs.length = 4)
    (ty : Trusted.MirSemantics.getElem? tys i =
      some (.ref .shared (.array byte 4)))
    (val : Trusted.MirSemantics.getElem? ls i =
      some (slot (.ptr (pointer id))))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t)) :
    WriterSteps.Reads x m {} dst tys ls ts (.ref .shared (.array byte 4))
      (.ref .shared ⟨i, [.deref]⟩) (.ptr (pointer id)) (tag x.next)
      (fun y => (y.path id).reader x.next) := by
  intro st eq
  subst m
  let ⟨good, y, step, ok, more, fresh⟩ := checkedBorrow valid reader found len
  change tbReborrowVal (x.apply st) none .default_ false
    (.ref .shared (.array byte 4)) (.ptr (pointer id)) (tag t) {} none [] =
      .ok (y.apply st, tag x.next) at step
  refine ⟨y, ?_, ok, more, fresh⟩
  change evalRefRvalueTb {} dst tys ls ts (x.apply st)
    (.ref .shared (.array byte 4)) .shared ⟨i, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb, lookupLocalFacts, lookupPointeeSize]
  rw [ty, val, tv]
  dsimp only [slot, readSlotValTb, Option.getD]
  rw [good, step]
  rfl

-- The cast moves the thin pointer out of its source. It validates both
-- representations and gives the slice its own shared tag.
theorem unsize (valid : Valid m x) (reader : (x.path id).reader t)
    (found : findAllocation id m.allocations =
      some ⟨id, 0, .mut, storage bs, true⟩)
    (len : bs.length = 4)
    (ty : Trusted.MirSemantics.getElem? tys i =
      some (.ref .shared (.array byte 4)))
    (val : Trusted.MirSemantics.getElem? ls i =
      some (slot (.ptr (pointer id))))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t))
    (st : StateTb) (eq : st.mem = m) :
    ∃ y, evalRvalueTb {} (some dst) tys ls ts (x.apply st) (slice .shared)
        (.cast .unsize (.move ⟨i, []⟩) (slice .shared)) [] =
        .ok (.slicePtr (pointer id) 4, tag x.next, ls.set i (.immediate none),
          ts.set i .none, y.apply st) ∧
      Valid m y ∧ Preserves x y ∧ (y.path id).reader x.next := by
  subst m
  let ⟨good, y, step, ok, more, fresh⟩ := checkedBorrow valid reader found len
  change tbReborrowVal (x.apply st) none .default_ false (slice .shared)
    (.slicePtr (pointer id) (UInt64.ofNat 4)) (tag t) {} none [] =
      .ok (y.apply st, tag x.next) at step
  have view : refValidInMemTb (x.apply st).mem .shared (.slice byte)
      (.slicePtr (pointer id) (UInt64.ofNat 4)) {} none [] = .ok () := by
    have checked := refValid_shared_of_mut
      (LeafTypes.sliceRef found (by rw [len]; decide))
    unfold LeafInput.arg at checked
    rw [len] at checked
    exact checked
  have move : evalOperandToSlotTb tys ls ts (x.apply st) (.move ⟨i, []⟩) =
      .ok (.ref .shared (.array byte 4), some (.ptr (pointer id)), tag t,
        ls.set i (.immediate none), ts.set i .none, x.apply st) := by
    dsimp only [evalOperandToSlotTb, readPlaceTb]
    rw [ty, val, tv]
    dsimp only [slot, liveUninitSlot]
    rw [LeafSlice.setLive val, LeafSlice.setLive tv]
    rfl
  refine ⟨y, ?_, ok, more, fresh⟩
  dsimp only [evalRvalueTb]
  rw [move]
  dsimp only [slice, lookupLocalFacts, lookupPointeeSize]
  rw [good, view, step]
  rfl

end WriterArray
