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
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Frame

public section

/-!
# Panics (`Anneal.AutoV2.Panic`)

`unwindOk` is the one place that decides which unwind actions the checker can
follow. A panic then ends the execution: it aborts, or it leaves every frame.
This module also covers the message constant that a panic evaluates.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The part of a program that the checker reads. It does not include the
entry point, so one check covers every body. -/
structure Env where
  bodies : List Body
  vtables : List VTableDesc
  panicStrategy : PanicStrategy
  handler : Bool
  overflowChecks : Bool

/-- The environment of a program. -/
@[expose] def envOf (p : Program) : Env :=
  ⟨p.bodies, p.vtables, p.panicStrategy, p.hasLocalPanicHandler,
    p.overflowChecks⟩

/-- A panic in a terminator with this unwind action ends the execution without
running a cleanup block. -/
@[expose] def unwindOk (ps : PanicStrategy) : UnwindAction → Bool
  | .cleanup _ => false
  | .continue_ => true
  | .terminate => true
  | .unreachable =>
    match ps with
    | .abort => true
    | .unwind => false

/-- A panic in this terminator is a safe outcome. -/
@[expose] def panicOk (E : Env) (uw : UnwindAction) : Bool :=
  !E.handler && unwindOk E.panicStrategy uw

/-- A string constant that the semantics can evaluate. -/
@[expose] noncomputable def strConstOk (c : ConstOperand) : Bool :=
  match c.lit with
  | .rodataRef bytes al off (some len) =>
    MirTy.beq c.ty (.ref .shared .str) &&
      Nat.blt bytes.length isizeMaxBytes && Nat.ble al 29 && Nat.beq off 0 &&
      Nat.beq len bytes.length &&
      match initBytes? (bytes.map rodataByteToAllocByte) with
      | some raw => validUtf8Bytes raw
      | none => false
  | _ => false

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- A new allocation does not disturb a frame. -/
theorem FrameOk.alloc (h : FrameOk W B tys st ls m) {aid : AllocId}
    {a : Allocation} {m' : MemoryState} (hNew : look m aid = none)
    (hu : MemUpd m aid a m') (hLen : a.bytes.length < isizeMaxBytes) :
    FrameOk W B tys st ls m' := by
  have hB : look B aid = none := by
    cases hb : look B aid with
    | none => rfl
    | some b =>
      exact match h.ext.keep aid b hb with
      | ⟨c, hc, _⟩ => by rw [hNew] at hc; injection hc
  refine ⟨h.ext.upd hu hB, h.wf.upd hu hLen, h.wdom, fun k ty hty => ?_,
    h.len, h.fresh, h.apart⟩
  exact match h.slots k ty hty with
  | ⟨s, sl, hs, hl, hOk⟩ => by
    exact ⟨s, sl, hs, hl, hOk.keep fun aid' al _ hal =>
      (hu.other aid' (fun he => by
        subst he
        rw [hNew] at hal
        injection hal)).trans hal⟩

theorem map_length {α β : Type} (f : α → β) : ∀ xs : List α,
    (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (map_length f xs)

/-- Evaluating a string constant allocates its bytes and yields a valid
reference to them. -/
theorem strConst_eval (h : FrameOk W B tys st ls m) {c : ConstOperand}
    (hc : strConstOk c = true) :
    ∃ p len m', evalOperandToSlotV2 tys ls m (.constant c) =
        .ok (.ref .shared .str, some (.slicePtr p len), ls, m') ∧
      validatePanicAbortArgs m' [(.ref .shared .str, .slicePtr p len)] =
        .ok () ∧
      FrameOk W B tys st ls m' := by
  exact match c, hc with
  | ⟨ty, .rodataRef bytes al off (some len)⟩, hc => by
    have h5 := bool_and_left hc
    have h4 := bool_and_left h5
    have h3 := bool_and_left h4
    have h2 := bool_and_left h3
    have hTy := Anneal.MirWp.mirTy_beq_sound _ _ (bool_and_left h2)
    have hLt := bool_and_right h2
    have hAl := bool_and_right h3
    have hOff := nat_eq_of_beq (bool_and_right h4)
    have hLen := nat_eq_of_beq (bool_and_right h5)
    have hUtf := bool_and_right hc
    dsimp only at hTy hLt hAl hOff hLen hUtf
    subst hTy
    subst hOff
    subst hLen
    cases hRaw : initBytes? (bytes.map rodataByteToAllocByte) with
    | none => rw [hRaw] at hUtf; injection hUtf
    | some raw =>
      rw [hRaw] at hUtf
      have hu := allocRodataMemory_upd m (bytes.map rodataByteToAllocByte) al
      have hSmall : bytes.length < isizeMaxBytes := (nat_blt_iff _ _).mp hLt
      have hLen : (bytes.map rodataByteToAllocByte).length = bytes.length :=
        map_length _ bytes
      have h64 : bytes.length < Nat.pow 2 64 :=
        Nat.lt_trans hSmall (by decide)
      have hTo : (UInt64.ofNat bytes.length).toNat = bytes.length :=
        toNat_uint64_ofNat_lt h64
      have hf : findAllocation m.nextAllocId
          (allocRodataMemory m (bytes.map rodataByteToAllocByte) al
            ).1.allocations =
          some (freshRodata m (bytes.map rodataByteToAllocByte) al) := hu.same
      have hNew : look m m.nextAllocId = none := by
        cases hl : look m m.nextAllocId with
        | none => rfl
        | some a => exact absurd (h.wf _ a hl).1 (Nat.lt_irrefl _)
      have hTake : ((bytes.map rodataByteToAllocByte).drop 0).take
          bytes.length = bytes.map rodataByteToAllocByte := by
        rw [← hLen]
        exact take_length _
      have hValid : refValidInMem
          (allocRodataMemory m (bytes.map rodataByteToAllocByte) al).1
          .shared .str (.slicePtr ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩
            (UInt64.ofNat bytes.length)) = .ok () := by
        have hR : sliceRefRawCheck
            (allocRodataMemory m (bytes.map rodataByteToAllocByte) al).1 false
            1 0 ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩
            (UInt64.ofNat bytes.length) =
            .ok (some (freshRodata m (bytes.map rodataByteToAllocByte)
              al)) := by
          unfold sliceRefRawCheck
          dsimp only
          rw [hTo, Nat.mul_one, hLt, hf]
          have hIB : isInBounds
              (freshRodata m (bytes.map rodataByteToAllocByte) al)
              (UInt64.ofNat 0).toNat bytes.length = true := by
            refine nat_ble_true ?_
            change 0 + bytes.length ≤ (bytes.map rodataByteToAllocByte).length
            rw [Nat.zero_add, hLen]
            exact Nat.le_refl _
          have hA : isAligned
              (freshRodata m (bytes.map rodataByteToAllocByte) al)
              (UInt64.ofNat 0).toNat 0 = true := by
            change (Nat.ble 0 al && Nat.beq (Nat.mod 0 (Nat.pow 2 0)) 0) = true
            rw [nat_ble_true (Nat.zero_le al)]
            rfl
          dsimp only
          rw [hIB, hA]
          rfl
        change (match sliceFromRawPartsCheck
            (allocRodataMemory m (bytes.map rodataByteToAllocByte) al).1 false
            1 0 ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩
            (UInt64.ofNat bytes.length) with
          | .ok _ => Except.ok ()
          | .error k => Except.error k) = _
        unfold sliceFromRawPartsCheck
        dsimp only
        rw [hR]
        dsimp only
        rw [hTo, Nat.mul_one]
        change (match (if !isSliceAllInit (((bytes.map
            rodataByteToAllocByte).drop 0).take bytes.length) then
              Except.error FaultKind.undefined
            else Except.ok (Val.slicePtr
              ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩
              (UInt64.ofNat bytes.length))) with
          | .ok _ => Except.ok ()
          | .error k => Except.error k) = _
        rw [hTake, isSliceAllInit_of_initBytes? hRaw]
        rfl
      have hStr : strSliceUtf8InMem
          (allocRodataMemory m (bytes.map rodataByteToAllocByte) al).1
          ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩
          (UInt64.ofNat bytes.length) = true := by
        unfold strSliceUtf8InMem
        rw [hTo]
        cases hz : Nat.beq bytes.length 0 with
        | true => rfl
        | false =>
          dsimp only
          rw [hf]
          change (if !Nat.beq (((bytes.map rodataByteToAllocByte).drop
              0).take bytes.length).length bytes.length then false
            else match initBytes? (((bytes.map rodataByteToAllocByte).drop
                0).take bytes.length) with
              | none => false
              | some raw => validUtf8Bytes raw) = true
          rw [hTake, hLen, nat_beq_refl, hRaw]
          exact hUtf
      refine ⟨⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩,
        UInt64.ofNat bytes.length, _, ?_, ?_, h.alloc hNew hu (by
          change (bytes.map rodataByteToAllocByte).length < _
          rw [hLen]
          exact hSmall)⟩
      · change evalRodataRefConstV2 (.ref .shared .str) bytes al 0
          (some bytes.length) ls m = _
        unfold evalRodataRefConstV2
        rw [hLt, hAl]
        change (if !Nat.blt bytes.length (Nat.pow 2 64) then
            Except.error FaultKind.unsupported
          else match refValidInMem
              (allocRodataMemory m (bytes.map rodataByteToAllocByte) al).1
              .shared .str
              (.slicePtr ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩
                (UInt64.ofNat bytes.length)) with
            | .error k => Except.error k
            | .ok () =>
              if !strSliceUtf8InMem
                  (allocRodataMemory m (bytes.map rodataByteToAllocByte) al).1
                  ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩
                  (UInt64.ofNat bytes.length) then
                Except.error FaultKind.unsupported
              else Except.ok (_, some _, ls, _)) = _
        rw [nat_blt_true h64, hValid]
        dsimp only
        rw [hStr]
        rfl
      · change (match refValidInMem _ .shared .str
            (.slicePtr ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩
              (UInt64.ofNat bytes.length)) with
          | .error k => Except.error k
          | .ok () =>
            if !strSliceUtf8InMem _
                ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩
                (UInt64.ofNat bytes.length) then
              Except.error FaultKind.unsupported
            else Except.ok ()) = _
        rw [hValid]
        dsimp only
        rw [hStr]
        rfl
  | ⟨_, .scalar _⟩, hc => by injection hc
  | ⟨_, .zeroSized⟩, hc => by injection hc
  | ⟨_, .rodataBytes _⟩, hc => by injection hc
  | ⟨_, .rodataRef _ _ _ none⟩, hc => by injection hc
  | ⟨_, .fnPtr _⟩, hc => by injection hc

end

end Anneal.AutoV2
