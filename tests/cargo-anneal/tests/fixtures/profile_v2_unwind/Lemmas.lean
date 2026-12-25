-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.BitVec.Lemmas
import Anneal.MirSymExec.V2.MemLawsCodec
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield
import Anneal.Stdlib.SliceExt

/-! What the proofs in `Proof.lean` need to know about integers, about the
elements of a `&[u8]`, and about local variables that are borrowed. -/

namespace Lemmas

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

abbrev usize (bits : BitVec 128) : Val := .scalar ⟨.isize, false, bits⟩
abbrev u8 (bits : BitVec 128) : Val := .scalar ⟨.i8, false, bits⟩

/-- A local that holds `v`. -/
abbrev im (v : Val) : LocalSlot := .immediate (some v)

/-- A local that is not initialized. -/
abbrev N : LocalSlot := .immediate none

/-- A local that holds `()`. -/
abbrev U : LocalSlot := im .unit

/-- A local without storage. -/
abbrev D : LocalSlot := .dead

/-! ## `usize` values -/

theorem decode_usize {bits : BitVec 128}
    (hT : truncateBits .isize bits = bits) :
    decodeScalar ⟨.isize, false, bits⟩ = Int.ofNat bits.toNat := by
  change Int.ofNat (truncateBits .isize bits).toNat = _
  rw [hT]

theorem lt_usize {a b : BitVec 128} (ha : truncateBits .isize a = a)
    (hb : truncateBits .isize b = b) :
    evalBinOp .lt (usize a) (usize b) =
      .ok (.bool (decide (Int.ofNat a.toNat < Int.ofNat b.toNat))) := by
  rw [← decode_usize ha, ← decode_usize hb]
  rfl

theorem eq_usize {a b : BitVec 128} (ha : truncateBits .isize a = a)
    (hb : truncateBits .isize b = b) :
    evalBinOp .eq (usize a) (usize b) =
      .ok (.bool (decide (Int.ofNat a.toNat = Int.ofNat b.toNat))) := by
  rw [← decode_usize ha, ← decode_usize hb]
  rfl

theorem check_usize {bits : BitVec 128} (hT : truncateBits .isize bits = bits) :
    checkValV2 (usize bits) (.int .isize false) = true :=
  checkVal_int_iff.mpr ⟨bits, rfl, hT⟩

/-! ## Elements of a `&[u8]` -/

/-- The byte at `k` is one that is initialized. -/
theorem take_one {k : Nat} : ∀ {bs : List AllocByte}, k < bs.length →
    isSliceAllInit ((bs.drop k).take 1) = true →
    ∃ b prov, (bs.drop k).take 1 = [.init b prov] := by
  intro bs hLt hInit
  cases hD : bs.drop k with
  | nil =>
    have hLen : (bs.drop k).length = bs.length - k := List.length_drop
    rw [hD] at hLen
    exact absurd hLen.symm (Nat.sub_ne_zero_of_lt hLt)
  | cons x rest =>
    rw [hD] at hInit
    cases x with
    | uninit => cases hInit
    | init b prov => exact ⟨b, prov, rfl⟩

theorem in_bounds {a : Allocation} {k : Nat} (h : k < a.bytes.length) :
    isInBounds a k 1 = true :=
  Nat.ble_eq_true_of_le h

theorem aligned_zero (a : Allocation) (k : Nat) : isAligned a k 0 = true := by
  unfold isAligned
  rw [show Nat.mod k (Nat.pow 2 0) = 0 from Nat.mod_one _]
  rfl

theorem decode_u8 (b : UInt8) (prov : Option AllocId) :
    ∃ bits, decodeValV2 profileV2TargetEndian (.int .i8 false)
        [.init b prov] = .ok (some (u8 bits)) ∧
      checkValV2 (u8 bits) (.int .i8 false) = true := by
  have hT : truncateBits .i8 (BitVec.ofNat 128 b.toNat) =
      BitVec.ofNat 128 b.toNat :=
    truncateBits_ofNat_of_lt .i8 b.toBitVec.isLt
  refine ⟨BitVec.ofNat 128 b.toNat, ?_,
    checkVal_int_iff.mpr ⟨_, rfl, hT⟩⟩
  change (match (if (truncateBits .i8 (BitVec.ofNat 128 (b.toNat + 256 * 0)) !=
        BitVec.ofNat 128 (b.toNat + 256 * 0)) = true then
      Except.error FaultKind.unsupported
    else Except.ok (Val.scalar ⟨.i8, false,
      truncateBits .i8 (BitVec.ofNat 128 (b.toNat + 256 * 0))⟩)) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = _
  rw [Nat.mul_zero, Nat.add_zero, hT, bne_self_eq_false]
  rfl

/-- A valid `v : &[u8]` has a byte at each index below `v.len()`, in any memory
that has the allocation of `v`. -/
theorem element {m : MemoryState} {p : PtrVal} {len : UInt64} {i : Nat}
    (hRef : refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ()) (hLt : i < len.toNat) :
    ∃ aid a byte, p.allocId = some aid ∧
      findAllocation aid m.allocations = some a ∧ a.live = true ∧
      p.offsetBytes.toNat + i < a.bytes.length ∧
      checkValV2 (u8 byte) (.int .i8 false) = true ∧
      ∀ m1 : MemoryState, findAllocation aid m1.allocations = some a →
        loadIndirectV2 m1 (.int .i8 false) ⟨aid, p.offsetBytes.toNat + i⟩ =
          .ok (some (u8 byte)) := by
  let ⟨_, _, hNone, hSome⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hRef)
  cases hAid : p.allocId with
  | none =>
    rw [(hNone hAid).2] at hLt
    exact absurd hLt (Nat.not_lt_zero _)
  | some aid =>
    let ⟨a, hFind, hLive, hLen, _, hInit⟩ := hSome aid hAid
    have hIn : p.offsetBytes.toNat + i < a.bytes.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hLt _) hLen
    let ⟨b, prov, hByte⟩ := take_one hIn
      (isSliceAllInit_drop_take _ _ i 1 a.bytes hLt hInit)
    let ⟨byte, hDec, hC⟩ := decode_u8 b prov
    refine ⟨aid, a, byte, rfl, hFind, hLive, hIn, hC, fun m1 hFind1 => ?_⟩
    have hRead : readBytes m1 ⟨aid, p.offsetBytes.toNat + i⟩ 1 0 =
        .ok [.init b prov] := by
      unfold readBytes
      rw [hFind1]
      dsimp only
      rw [hLive, in_bounds hIn, aligned_zero, hByte]
      rfl
    change (match readBytes m1 ⟨aid, p.offsetBytes.toNat + i⟩ 1 0 with
      | .error k => Except.error k
      | .ok bytes => decodeValV2 profileV2TargetEndian (.int .i8 false)
          bytes) = _
    rw [hRead]
    exact hDec

/-- `len` as the `usize` that `PtrMetadata` gives. -/
noncomputable abbrev lenBits (len : UInt64) : BitVec 128 :=
  truncateBits .isize (BitVec.ofNat 128 len.toNat)

theorem lenBits_toNat (len : UInt64) : (lenBits len).toNat = len.toNat := by
  have hLt : len.toNat < 2 ^ 64 := len.toBitVec.isLt
  unfold lenBits
  rw [truncateBits_ofNat_of_lt .isize hLt]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hLt (by decide))

/-- `PtrMetadata(copy _1)`. -/
theorem read_len {bl : List MirTy} {l : List LocalSlot} {m : MemoryState}
    {p : PtrVal} {len : UInt64}
    (hTy : Trusted.MirSemantics.getElem? bl 1 =
      some (.ref .shared (.slice (.int .i8 false))))
    (hSlot : Trusted.MirSemantics.getElem? l 1 = some (im (.slicePtr p len)))
    (hRef : refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ()) :
    evalRvalueV2 bl l m (.int .isize false)
        (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)) =
      .ok (usize (lenBits len), l, m) := by
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  change (match refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) with
    | .error k => Except.error k
    | .ok () => Except.ok (usize (lenBits len), l, m)) = _
  rw [hRef]

/-- `v.len()`. -/
theorem call_len {m : MemoryState} {p : PtrVal} {len : UInt64}
    (hRef : refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ()) :
    execCoreCallWithMemOutcome m .sliceLen
        [(.ref .shared (.slice (.int .i8 false)), .slicePtr p len)]
        (.int .isize false) =
      .ok (usize (lenBits len)) m := by
  have hOp : execCoreCallOp m .sliceLen
      [(.ref .shared (.slice (.int .i8 false)), .slicePtr p len)]
      (.int .isize false) = .ok (usize (lenBits len)) := by
    unfold execCoreCallOp
    dsimp only
    rw [ite_bool_false (b := !MirTy.beq (.int .isize false) (.int .isize false))
      rfl, hRef]
  unfold execCoreCallWithMemOutcome
  dsimp only
  rw [hOp]

/-- `v.get_unchecked(i)`, where `i` is in bounds. -/
theorem call_get {m : MemoryState} {p : PtrVal} {len : UInt64}
    {i : BitVec 128} {aid : AllocId} {a : Allocation}
    (hRef : refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ()) (hT : truncateBits .isize i = i)
    (hLt : i.toNat < len.toNat) (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a) (hLive : a.live = true)
    (hIn : p.offsetBytes.toNat + i.toNat < a.bytes.length) :
    execCoreCallWithMemOutcome m .sliceGetUncheckedIndex
        [(.ref .shared (.slice (.int .i8 false)), .slicePtr p len),
          (.int .isize false, usize i)] (.ref .shared (.int .i8 false)) =
      .ok (.ptr { p with
        offsetBytes := UInt64.ofNat (p.offsetBytes.toNat + i.toNat) }) m := by
  have hMax := (sliceFromRawPartsCheck_u8_inv
    (sliceCheck_of_refValidInMem hRef)).2.1
  have hAdd : ptrAddInMem m 1 p (truncateBits .isize i).toNat =
      .ok { p with
        offsetBytes := UInt64.ofNat (p.offsetBytes.toNat + i.toNat) } := by
    unfold ptrAddInMem
    dsimp only
    rw [hT, Nat.mul_one, show Nat.blt i.toNat isizeMaxBytes = true from
      Nat.ble_eq_true_of_le (Nat.lt_trans hLt hMax), hAid]
    dsimp only
    rw [ite_bool_false (b := !true) rfl, hFind]
    dsimp only
    rw [hLive, Nat.ble_eq_true_of_le (Nat.le_of_lt hIn)]
    rfl
  have hOp := Anneal.Stdlib.SliceExt.coreCall_sliceGetUncheckedIndex_ok
    (outMut := .shared) (elem := .int .i8 false) (lay := ⟨1, 0⟩)
    (idxSv := ⟨.isize, false, i⟩) rfl rfl hRef (by rw [hT]; exact hLt) rfl hAdd
  unfold execCoreCallWithMemOutcome
  dsimp only
  rw [hOp]

/-! ## Borrowed integers -/

/-- The allocation of a local `usize` that is borrowed. -/
abbrev cell (id : AllocId) (bytes : List AllocByte) : Allocation :=
  { allocId := id, alignLog2 := 3, mutability := .mut, bytes := bytes,
    live := true }

/-- The reference to it. -/
abbrev ref (id : AllocId) : Val := .ptr ⟨some id, 0, .isize⟩

/-- `bytes` are the bytes of `bits`. -/
structure Encodes (bits : BitVec 128) (bytes : List AllocByte) : Prop where
  encode : encodeValV2 profileV2TargetEndian (.int .isize false)
    (usize bits) = .ok bytes
  length : bytes.length = 8
  decode : decodeValV2 profileV2TargetEndian (.int .isize false) bytes =
    .ok (some (usize bits))

theorem encodes {bits : BitVec 128} (hT : truncateBits .isize bits = bits) :
    ∃ bytes, Encodes bits bytes :=
  let ⟨bytes, h, hL, hD⟩ :=
    Anneal.MirSymExec.V2.decodeValV2_encodeValV2_int (check_usize hT)
  ⟨bytes, h, hL, hD⟩

theorem find_middle {x : Allocation} {after : List Allocation} :
    ∀ {before : List Allocation}, (∀ a, a ∈ before → a.allocId ≠ x.allocId) →
      findAllocation x.allocId (before ++ x :: after) = some x
  | [], _ => findAllocation_cons_eq (Nat.beq_refl _)
  | a :: rest, h => by
    rw [List.cons_append, findAllocation_cons_ne (h a (.head _))]
    exact find_middle (fun b hb => h b (.tail _ hb))

theorem replace_middle {x x' : Allocation} {after : List Allocation}
    (hId : x.allocId = x'.allocId) :
    ∀ {before : List Allocation}, (∀ a, a ∈ before → a.allocId ≠ x.allocId) →
      replaceAllocation x' (before ++ x :: after) = before ++ x' :: after
  | [], _ => by
    unfold replaceAllocation
    dsimp only [List.nil_append]
    rw [hId, Nat.beq_refl]
    rfl
  | a :: rest, h => by
    have hNe : Nat.beq a.allocId x'.allocId = false := by
      cases hB : Nat.beq a.allocId x'.allocId with
      | false => rfl
      | true =>
        exact absurd ((Nat.eq_of_beq_eq_true hB).trans hId.symm)
          (h a (.head _))
    rw [List.cons_append, replaceAllocation_cons_ne hNe]
    exact congrArg (a :: ·) (replace_middle hId (fun b hb => h b (.tail _ hb)))

/-- Reading a borrowed local, or through the reference to it. -/
theorem load_cell {m : MemoryState} {id : AllocId} {bits : BitVec 128}
    {bytes : List AllocByte} (hE : Encodes bits bytes)
    (hFind : findAllocation id m.allocations = some (cell id bytes)) :
    loadIndirectV2 m (.int .isize false) ⟨id, 0⟩ = .ok (some (usize bits)) := by
  have hRead : readBytes m ⟨id, 0⟩ 8 3 = .ok bytes := by
    unfold readBytes
    rw [hFind]
    change (if (!Nat.ble (0 + 8) bytes.length || false) = true then
      Except.error FaultKind.undefined else Except.ok (bytes.take 8)) = _
    rw [hE.length, ← hE.length, List.take_length, hE.length]
    rfl
  change (match readBytes m ⟨id, 0⟩ 8 3 with
    | .error k => Except.error k
    | .ok bytes => decodeValV2 profileV2TargetEndian (.int .isize false)
        bytes) = _
  rw [hRead]
  exact hE.decode

theorem ref_valid {m : MemoryState} {id : AllocId} {bits : BitVec 128}
    {bytes : List AllocByte} (hE : Encodes bits bytes)
    (hFind : findAllocation id m.allocations = some (cell id bytes)) :
    refValidInMem m .shared (.int .isize false) (ref id) = .ok () := by
  change (match findAllocation id m.allocations with
    | none => Except.error FaultKind.undefined
    | some a =>
      if (!a.live || !isInBounds a 0 8 || !isAligned a 0 3) = true then
        Except.error FaultKind.undefined
      else
        match decodeValV2 profileV2TargetEndian (.int .isize false)
            (a.bytes.take 8) with
        | .ok (some v) => recOwnedValidFromV2 m false [id] (.int .isize false) v
        | .ok none => Except.error FaultKind.undefined
        | .error e => Except.error e) = _
  rw [hFind]
  change (if (!Nat.ble (0 + 8) bytes.length || false) = true then
      Except.error FaultKind.undefined
    else
      match decodeValV2 profileV2TargetEndian (.int .isize false)
          (bytes.take 8) with
      | .ok (some v) => recOwnedValidFromV2 m false [id] (.int .isize false) v
      | .ok none => Except.error FaultKind.undefined
      | .error e => Except.error e) = _
  rw [hE.length, ← hE.length, List.take_length, hE.length, hE.decode]
  rfl

/-- `&_k` moves the local to memory. -/
theorem borrow {bl : List MirTy} {l l1 : List LocalSlot} {m : MemoryState}
    {k : LocalId} {bits : BitVec 128} {bytes : List AllocByte}
    (hE : Encodes bits bytes)
    (hNew : ∀ a, a ∈ m.allocations → a.allocId < m.nextAllocId)
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.int .isize false))
    (hSlot : Trusted.MirSemantics.getElem? l k = some (im (usize bits)))
    (hSet : Trusted.MirSemantics.setElem? l k
      (.indirect ⟨m.nextAllocId, 0⟩) = some l1) :
    evalRvalueV2 bl l m (.ref .shared (.int .isize false))
        (.ref .shared ⟨k, []⟩) =
      .ok (ref m.nextAllocId, l1, { m with
        nextAllocId := m.nextAllocId + 1
        allocations := m.allocations ++ [cell m.nextAllocId bytes] }) := by
  have hNe : ∀ a, a ∈ m.allocations → a.allocId ≠ m.nextAllocId :=
    fun a ha => Nat.ne_of_lt (hNew a ha)
  have hStore : storeIndirectV2 { m with
        nextAllocId := m.nextAllocId + 1
        allocations := m.allocations ++
          [cell m.nextAllocId (List.replicate 8 .uninit)] }
      (.int .isize false) ⟨m.nextAllocId, 0⟩ (usize bits) =
      .ok { m with
        nextAllocId := m.nextAllocId + 1
        allocations := m.allocations ++ [cell m.nextAllocId bytes] } := by
    unfold storeIndirectV2
    rw [show layoutOfTyV2 (.int .isize false) = some ⟨8, 3⟩ from rfl]
    dsimp only
    rw [hE.encode]
    dsimp only
    unfold writeBytes
    dsimp only
    rw [find_middle (x := cell m.nextAllocId (List.replicate 8 .uninit)) hNe]
    dsimp only
    rw [hE.length]
    change Except.ok { m with
      nextAllocId := m.nextAllocId + 1
      allocations := replaceAllocation (cell m.nextAllocId ([] ++ bytes ++ []))
        (m.allocations ++
          [cell m.nextAllocId (List.replicate 8 .uninit)]) } = _
    rw [List.nil_append, List.append_nil,
      replace_middle (x := cell m.nextAllocId (List.replicate 8 .uninit))
        (x' := cell m.nextAllocId bytes) rfl hNe]
  have hProm : promoteLocalToMemory bl l m k =
      .ok (.int .isize false, ⟨m.nextAllocId, 0⟩, l1, { m with
        nextAllocId := m.nextAllocId + 1
        allocations := m.allocations ++ [cell m.nextAllocId bytes] }) := by
    unfold promoteLocalToMemory
    rw [hTy, hSlot]
    change (match storeIndirectV2 { m with
          nextAllocId := m.nextAllocId + 1
          allocations := m.allocations ++
            [cell m.nextAllocId (List.replicate 8 .uninit)] }
        (.int .isize false) ⟨m.nextAllocId, 0⟩ (usize bits) with
      | .error e => Except.error e
      | .ok m2 =>
        match Trusted.MirSemantics.setElem? l k
            (.indirect ⟨m.nextAllocId, 0⟩) with
        | some l2 => Except.ok (MirTy.int .isize false,
            (⟨m.nextAllocId, 0⟩ : MemPlace), l2, m2)
        | none => Except.error FaultKind.unsupported) = _
    rw [hStore]
    dsimp only
    rw [hSet]
  have hRef := ref_valid (m := { m with
      nextAllocId := m.nextAllocId + 1
      allocations := m.allocations ++ [cell m.nextAllocId bytes] }) hE
    (find_middle (x := cell m.nextAllocId bytes) hNe)
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  rw [hProm]
  change (match refValidInMem _ .shared (.int .isize false)
      (ref m.nextAllocId) with
    | .error e => Except.error e
    | .ok () => Except.ok (ref m.nextAllocId, l1, _)) = _
  rw [hRef]

/-- The memory of a local goes away with its frame. -/
theorem free {m : MemoryState} {id : AllocId} {bytes : List AllocByte}
    {before after : List Allocation}
    (hAllocs : m.allocations = before ++ cell id bytes :: after)
    (hNe : ∀ a, a ∈ before → a.allocId ≠ id) :
    deallocateStack m ⟨id, 0⟩ = .ok { m with
      allocations :=
        before ++ { cell id bytes with live := false } :: after } := by
  unfold deallocateStack
  dsimp only
  rw [ite_bool_false (b := !Nat.beq 0 0) rfl, hAllocs,
    find_middle (x := cell id bytes) hNe]
  dsimp only
  rw [ite_bool_false (b := !true) rfl, replace_middle (x := cell id bytes)
    (x' := { cell id bytes with live := false }) rfl hNe]

/-- `copy _k` of a borrowed local. -/
theorem read_cell {bl : List MirTy} {l : List LocalSlot} {m : MemoryState}
    {k : LocalId} {id : AllocId} {bits : BitVec 128}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.int .isize false))
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect ⟨id, 0⟩))
    (hLoad : loadIndirectV2 m (.int .isize false) ⟨id, 0⟩ =
      .ok (some (usize bits))) :
    evalRvalueV2 bl l m (.int .isize false) (.use (.copy ⟨k, []⟩)) =
      .ok (usize bits, l, m) := by
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  change (match (match loadIndirectV2 m (.int .isize false) ⟨id, 0⟩ with
      | .error e => Except.error e
      | .ok v => Except.ok (MirTy.int .isize false, v, l, m)) with
    | .error e => Except.error e
    | .ok (ty, v, l1, m1) =>
      if (!MirTy.beq ty (.int .isize false)) = true then
        Except.error FaultKind.unsupported
      else match v with
        | some v => Except.ok (v, l1, m1)
        | none => Except.error FaultKind.undefined) = _
  rw [hLoad]
  rfl

/-- `copy (*_k)` through a reference to an integer. -/
theorem read_ref {bl : List MirTy} {l : List LocalSlot} {m : MemoryState}
    {k : LocalId} {id : AllocId} {offset : UInt64} {w : IntWidth}
    {bits : BitVec 128}
    (hTy : Trusted.MirSemantics.getElem? bl k =
      some (.ref .shared (.int w false)))
    (hSlot : Trusted.MirSemantics.getElem? l k =
      some (im (.ptr ⟨some id, offset, .isize⟩)))
    (hLoad : loadIndirectV2 m (.int w false) ⟨id, offset.toNat⟩ =
      .ok (some (.scalar ⟨w, false, bits⟩))) :
    evalRvalueV2 bl l m (.int w false) (.use (.copy ⟨k, [.deref]⟩)) =
      .ok (.scalar ⟨w, false, bits⟩, l, m) := by
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  cases w <;>
    (change (match (match loadIndirectV2 m _ ⟨id, offset.toNat⟩ with
        | .error e => Except.error e
        | .ok v => Except.ok (_, v, l, m)) with
      | .error e => Except.error e
      | .ok (ty, v, l1, m1) =>
        if (!MirTy.beq ty _) = true then
          Except.error FaultKind.unsupported
        else match v with
          | some v => Except.ok (v, l1, m1)
          | none => Except.error FaultKind.undefined) = _
     rw [hLoad]
     rfl)

end Lemmas
