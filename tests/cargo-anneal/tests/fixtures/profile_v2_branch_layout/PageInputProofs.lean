-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageInputSpec
import Anneal.MirWp
import Anneal.MirSymExec.V2.Program.Arguments
import Init.Data.List.TakeDrop
import Init.Data.UInt.Lemmas

namespace PageInput
open Spec Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

private theorem data (xs : Bytes) :
    isSliceAllInit (storage xs) = true ∧
    anyByteHasProv (storage xs) = false ∧
    initBytes? (storage xs) = some (xs.map UInt8.ofBitVec) ∧
    (xs.map UInt8.ofBitVec).map UInt8.toBitVec = xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    let ⟨a, b, c, d⟩ := ih
    refine ⟨a, b, ?_, ?_⟩
    · unfold storage at c ⊢
      rw [List.map_cons, initBytes?, c]
      rfl
    · rw [List.map_cons, List.map_cons, d]

theorem width_ok {w : Option Nat} (hw : fits w) :
    checkValV2 (width w) (.option (.int .isize false)) = true := by
  cases w with
  | none => rfl
  | some n =>
    exact unsigned_ok (w := .isize)
      (x := BitVec.ofNat 128 n) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hw n rfl))

theorem supply (mode : Mutability) {xs : Bytes} (h : xs.length < isizeMaxBytes) :
    let cm := supplied mode xs
    let n := UInt64.ofNat xs.length
    validCallerMemory cm = true ∧
    refValidInMem (entryMemoryWithCaller cm) mode (.slice (.int .i8 false))
      (.slicePtr base n) = .ok () ∧
    Reads cm (.slicePtr base n) xs ∧ buffer cm base n = some xs := by
  intro cm n
  let m := entryMemoryWithCaller cm
  let a : Allocation := ⟨1, 0, mode, storage xs, true⟩
  have found : findAllocation 1 m.allocations = some a := rfl
  have al : (storage xs).length = xs.length := List.length_map _
  have len : n.toNat = xs.length :=
    toNat_uint64_ofNat_lt (Nat.lt_trans h (by decide))
  have endOk : isInBounds a 0 xs.length = true := by
    change Nat.ble (0 + xs.length) (storage xs).length = true
    rw [Nat.zero_add, al]
    exact nat_ble_true (Nat.le_refl _)
  have get : readBytes m ⟨1, 0⟩ n.toNat 0 = .ok (storage xs) := by
    rw [len, readBytes_ok_of_alloc found rfl endOk (isAligned_zero a _)]
    exact congrArg Except.ok (List.take_of_length_le (Nat.le_of_eq al))
  let ⟨init, plain, bytes, same⟩ := data xs
  have small := nat_blt_true h
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (true && Nat.blt (storage xs).length isizeMaxBytes &&
      true && true) = true
    rw [al, small]
    rfl
  · apply refValidInMem_of_sliceCheck
    have raw : sliceRefRawCheck m (mode.beq .mut) 1 0 base n = .ok (some a) := by
      unfold sliceRefRawCheck
      dsimp only
      rw [len, Nat.mul_one, small, found]
      change (if !a.live || !isInBounds a 0 xs.length || !isAligned a 0 0
        then Except.error FaultKind.undefined
        else if mode.beq .mut && Nat.blt 0 xs.length && !mode.beq .mut then
          .error .undefined else .ok (some a)) = _
      rw [endOk, isAligned_zero]
      cases mode with
      | shared => rfl
      | «mut» =>
        rw [show (!Mutability.beq .mut .mut) = false from rfl, Bool.and_false]
        rfl
    unfold sliceFromRawPartsCheck
    rw [raw]
    dsimp only
    rw [len, Nat.mul_one]
    change (if !isSliceAllInit ((storage xs).take xs.length)
        then Except.error FaultKind.undefined else .ok _) = _
    rw [List.take_of_length_le (Nat.le_of_eq al), init]
    rfl
  · have read : byteCmpRead m base n.toNat = .ok (xs.map UInt8.ofBitVec) := by
      unfold byteCmpRead
      cases e : Nat.beq n.toNat 0 with
      | true =>
        rw [List.eq_nil_of_length_eq_zero (len.symm.trans
          (Nat.eq_of_beq_eq_true e))]
        rfl
      | false =>
        dsimp only [base]
        rw [show (0 : UInt64).toNat = 0 from rfl, get]
        dsimp only
        rw [plain, bytes]
        rfl
    have sz : (xs.map UInt8.ofBitVec).length = n.toNat :=
      (List.length_map _).trans len.symm
    have view := Reads.slice base n _ read sz
    rw [same] at view
    exact view
  · change (match readBytes m ⟨1, 0⟩ n.toNat 0 with
      | .error _ => none
      | .ok bs => (initBytes? bs).map (List.map UInt8.toBitVec)) = _
    rw [get]
    dsimp only
    rw [bytes]
    exact congrArg some same

end PageInput

namespace CountReceiver
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas

theorem putField (before old after bs : List AllocByte) {off : Nat}
    (start : before.length = off) (len : bs.length = old.length) :
    overwriteBytesAt (before ++ (old ++ after)) off bs =
      some (before ++ (bs ++ after)) := by
  subst off
  have room : before.length + bs.length ≤
      (before ++ (old ++ after)).length := by
    rw [len, List.length_append, List.length_append]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  unfold overwriteBytesAt
  rw [nat_ble_true room, ite_bool_true rfl, List.take_left, len,
    ← List.append_assoc before old, ← List.length_append, List.drop_left,
    List.append_assoc]

end CountReceiver
