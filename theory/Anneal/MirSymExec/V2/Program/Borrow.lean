-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Stack
public import Anneal.MirSymExec.V2.Program.Statements

public section

/-!
# Shared borrows of initialized locals

Promotion changes both the local slot and the memory. For an immediate
value check its codec and validate the new reference. For an indirect
local validate a reference to the existing slot. Neither case assumes the
address will stay readable.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

@[expose] def spillable : MirTy → Bool
  | .int _ _ | .bool | .option _ | .adtEnum _ _ => true
  | _ => false

/-- Evidence needed to read through a fresh shared reference.
Exclude receivers with their own specialized validity check. -/
@[expose] def Readable (ty : MirTy) (v : Val) (l : LayoutData) : Prop :=
  RoundTrip ty v l ∧ spillable ty = true ∧ isKeyEnumReceiverV2 ty = false ∧
    isSupportedV2PointeeTy ty = true ∧
    tyContainsUnsafeCellOrAtomic ty = false ∧
    ∀ m id, recOwnedValidFromV2 m false [id] ty v = .ok ()

private theorem cursor_disjoint (l : AdtEnumLayout) (vs : List MirTy)
    (hs : isSupportedV2PointeeTy (.adtEnum l vs) = true) :
    isCursorOption (.adtEnum l vs) = false := by
  cases vs with
  | nil => rfl
  | cons v vs =>
    cases v with
    | struct_ _ xs =>
      cases xs with
      | nil =>
        cases vs with
        | nil => rfl
        | cons w ws =>
          cases w with
          | struct_ _ ys =>
            cases ys with
            | nil => rfl
            | cons y ys =>
              cases y with
              | ref _ _ => cases (show false = true from hs)
              | _ => rfl
          | _ => rfl
      | cons _ _ => rfl
    | _ => rfl

theorem valid_spill {m : MemoryState} {ty : MirTy} {v : Val} {l : LayoutData}
    (hf : Fresh m) (h : Readable ty v l) :
    refValidInMem (spill m ty v l) .shared ty (.ptr (pointer m)) = .ok () := by
  let ⟨hc, htag, hk, hs, hu, ho⟩ := h
  have cursor : isCursorOption ty = false := by
    cases ty with
    | adtEnum t vs => exact cursor_disjoint t vs hs
    | _ => rfl
  have plain : keyBufferLoansV2 (spill m ty v l) ty v = .ok [] := by
    cases ty with
    | option elem =>
      cases elem with
      | ref _ _ => cases (show false = true from hs)
      | _ => rfl
    | _ => cases htag <;> rfl
  have hs' : (unsupportedSizedRefV2 ty) = false := by
    rw [unsupportedSizedRefV2, hs]
    rfl
  have hfind : findAllocation m.nextAllocId (spill m ty v l).allocations =
      some (stackAlloc m l (stored ty v) true) := find_extend hf _ _ _
  have hcheck : (!(stackAlloc m l (stored ty v) true).live ||
      !isInBounds (stackAlloc m l (stored ty v) true) 0 l.size ||
      !isAligned (stackAlloc m l (stored ty v) true) 0 l.alignLog2) = false := by
    rw [stack_bounds m l _ hc.bytes.2.1, stack_aligned]
    rfl
  have hdec : decodeValV2 profileV2TargetEndian ty
      (((stackAlloc m l (stored ty v) true).bytes.drop 0).take l.size) =
      .ok (some v) := by
    dsimp only [stackAlloc]
    rw [List.drop_zero, ← hc.bytes.2.1, take_all]
    exact hc.bytes.2.2
  have hm : (Mutability.beq .shared .mut && Nat.blt 0 l.size &&
      !Mutability.beq (stackAlloc m l (stored ty v) true).mutability .mut) =
      false := rfl
  have hp : (pointer m).allocId = some m.nextAllocId := rfl
  have hz : (pointer m).offsetBytes.toNat = 0 := rfl
  cases ty <;> cases htag <;>
      (unfold refValidInMem
       dsimp only
       rw [ite_bool_false cursor, ite_bool_false hk, ite_bool_false hs', hc.1]
       dsimp only
       rw [hp]
       dsimp only
       rw [hfind]
       dsimp only
       rw [hz, ite_bool_false hcheck, ite_bool_false hm]
       rw [ite_bool_false hu, hdec]
       dsimp only
       rw [ite_bool_false (by rfl)]
       rw [plain]
       exact ho _ _)

@[expose] noncomputable def borrow (tys : List MirTy) (ls : List LocalSlot)
    (m : MemoryState) (dst : MirTy) (id : LocalId) : Plan RvResult :=
  match Trusted.MirSemantics.getElem? tys id,
      Trusted.MirSemantics.getElem? ls id with
  | some ty, some (.immediate (some v)) =>
    if MirTy.beq dst (.ref .shared ty) then
      match layoutOfTyV2 ty with
      | none => .stuck
      | some l =>
        match Trusted.MirSemantics.setElem? ls id (.indirect (address m)) with
        | none => .stuck
        | some ls' =>
          .require (Fresh m ∧ Readable ty v l)
            (.leaf (.ok (.ptr (pointer m), ls', spill m ty v l)))
    else .stuck
  | some ty, some (.indirect mp) =>
    let ptr := Val.ptr ⟨some mp.allocId, UInt64.ofNat mp.offset, .isize⟩
    .require (isUnsizedTy ty = false ∧ MirTy.beq dst (.ref .shared ty) = true ∧
      refValidInMem m .shared ty ptr = .ok ()) (.leaf (.ok (ptr, ls, m)))
  | _, _ => .stuck

theorem borrow_sound (b : Body) (ls : List LocalSlot)
    (m : MemoryState) (dst : MirTy) (id : LocalId) :
    (borrow b.locals ls m dst id).Represents
      (evalRvalueV2 b.locals ls m dst (.ref .shared ⟨id, []⟩) b.vtables) := by
  unfold borrow
  cases ht : Trusted.MirSemantics.getElem? b.locals id with
  | none => exact Plan.represents_stuck _
  | some ty =>
    cases hv : Trusted.MirSemantics.getElem? ls id with
    | none => exact Plan.represents_stuck _
    | some s =>
      cases s with
      | immediate opt =>
        cases opt with
        | none => exact Plan.represents_stuck _
        | some v =>
          dsimp only
          cases hd : MirTy.beq dst (.ref .shared ty) with
          | false => exact Plan.represents_stuck _
          | true =>
            rw [ite_bool_true rfl]
            cases hl : layoutOfTyV2 ty with
            | none => exact Plan.represents_stuck _
            | some l =>
              dsimp only
              cases hw : Trusted.MirSemantics.setElem? ls id
                  (.indirect (address m)) with
              | none => exact Plan.represents_stuck _
              | some ls' =>
                apply Plan.represents_require
                intro h
                have hp : promoteLocalToMemory b.locals ls m id =
                    .ok (ty, address m, ls', spill m ty v l) := by
                  unfold promoteLocalToMemory
                  rw [ht, hv]
                  dsimp only
                  rw [hl]
                  change (match storeIndirectV2 (allocateStack m l).1 ty
                      (address m) v with
                    | .error k => Except.error k
                    | .ok m' =>
                      match Trusted.MirSemantics.setElem? ls id
                          (.indirect (address m)) with
                      | some ls'' => Except.ok (ty, address m, ls'', m')
                      | none => Except.error FaultKind.unsupported) = _
                  rw [store_fresh h.1 h.2.1, hw]
                have href : refValidInMem (spill m ty v l) .shared ty
                    (.ptr ⟨some (address m).allocId,
                      UInt64.ofNat (address m).offset, .isize⟩) = .ok () :=
                  valid_spill h.1 h.2
                simp only [evalRvalueV2, evalRefRvalueV2, hp, hd,
                  ite_bool_false (b := !true) rfl, href]
                exact Plan.represents_leaf _
      | indirect mp =>
        apply Plan.represents_require
        intro h
        let ⟨hs, hd, hr⟩ := h
        have hp : promoteLocalToMemory b.locals ls m id = .ok (ty, mp, ls, m) := by
          unfold promoteLocalToMemory
          rw [ht, hv]
          dsimp only
          rw [ite_bool_false hs]
        simp only [evalRvalueV2, evalRefRvalueV2, hp, hd,
          ite_bool_false (b := !true) rfl, hr]
        exact Plan.represents_leaf _
      | _ => exact Plan.represents_stuck _

end Anneal.MirSymExec.V2.ProgramExec
