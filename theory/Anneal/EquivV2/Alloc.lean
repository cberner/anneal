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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Lists
public import Anneal.EquivV2.Borrow

public section

/-!
# Allocations of a frame (`Anneal.EquivV2.Alloc`)

A reference to a constant allocates the constant, and the first borrow of a
local moves the local into memory. Neither depends on the rest of the frame.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Exchange the slots in the result of an operand that changes memory. -/
@[expose] def relistL {α β : Type} (ls : List LocalSlot) :
    Except FaultKind (α × β × List LocalSlot × MemoryState) →
      Except FaultKind (α × β × List LocalSlot × MemoryState)
  | .ok (a, b, _, m) => .ok (a, b, ls, m)
  | .error k => .error k

/-- References to constants that the comparison supports. -/
@[expose] def refConstOk (c : ConstOperand) : Bool :=
  match c.lit, c.ty with
  | .rodataRef _ _ _ none, .ref .shared _ => true
  | .rodataRef _ _ _ (some _), .ref .shared (.slice _) => true
  | .rodataRef _ _ _ (some _), .ref .shared .str => true
  | _, _ => false

theorem rodata_sized (pt : MirTy) (bytes : List RodataByte) (al off : Nat)
    (ls : List LocalSlot) (m : MemoryState) :
    evalRodataRefConstV2 (.ref .shared pt) bytes al off none ls m =
      if !Nat.blt bytes.length isizeMaxBytes || !Nat.ble al 29 ||
          !Nat.blt off (Nat.pow 2 64) then .error .unsupported
      else
        let allocBytes := bytes.map rodataByteToAllocByte
        let r := allocRodataMemory m allocBytes al
        let ptr : PtrVal := ⟨some r.2, UInt64.ofNat off, .isize⟩
        if isUnsizedTy pt || !rodataPointeeOkV2 pt allocBytes off then
          .error .unsupported
        else
          match refValidInMem r.1 .shared pt (.ptr ptr) with
          | .error k => .error k
          | .ok () => .ok (.ref .shared pt, some (.ptr ptr), ls, r.1) := by
  cases pt <;> rfl

theorem rodata_relist {c : ConstOperand} (h : refConstOk c = true)
    (tys τ : List MirTy) (ls ρ : List LocalSlot) (m : MemoryState) :
    evalOperandToSlotV2 τ ρ m (.constant c) =
      relistL ρ (evalOperandToSlotV2 tys ls m (.constant c)) := by
  exact match c with
  | ⟨ty, lit⟩ => by
    cases lit with
    | rodataRef bytes al off len =>
      change evalRodataRefConstV2 ty bytes al off len ρ m =
        relistL ρ (evalRodataRefConstV2 ty bytes al off len ls m)
      cases ty with
      | ref mu pt =>
        cases mu with
        | «mut» => cases len <;> cases pt <;> injection h
        | shared =>
          cases len with
          | none =>
            rw [rodata_sized, rodata_sized]
            cases (!Nat.blt bytes.length isizeMaxBytes || !Nat.ble al 29 ||
              !Nat.blt off (Nat.pow 2 64)) with
            | true => rfl
            | false =>
              dsimp only
              cases (isUnsizedTy pt || !rodataPointeeOkV2 pt
                (bytes.map rodataByteToAllocByte) off) with
              | true => rfl
              | false =>
                cases refValidInMem (allocRodataMemory m
                    (bytes.map rodataByteToAllocByte) al).1 .shared pt
                    (.ptr ⟨some (allocRodataMemory m
                      (bytes.map rodataByteToAllocByte) al).2,
                      UInt64.ofNat off, .isize⟩) <;> rfl
          | some n =>
            cases pt with
            | slice e =>
              unfold evalRodataRefConstV2
              cases (!Nat.blt bytes.length isizeMaxBytes || !Nat.ble al 29 ||
                !Nat.blt off (Nat.pow 2 64)) with
              | true => rfl
              | false =>
                dsimp only
                cases !Nat.blt n (Nat.pow 2 64) with
                | true => rfl
                | false =>
                  cases refValidInMem (allocRodataMemory m
                    (bytes.map rodataByteToAllocByte) al).1 .shared (.slice e)
                    (.slicePtr ⟨some (allocRodataMemory m
                      (bytes.map rodataByteToAllocByte) al).2,
                      UInt64.ofNat off, .isize⟩ (UInt64.ofNat n)) <;> rfl
            | str =>
              unfold evalRodataRefConstV2
              cases (!Nat.blt bytes.length isizeMaxBytes || !Nat.ble al 29 ||
                !Nat.blt off (Nat.pow 2 64)) with
              | true => rfl
              | false =>
                dsimp only
                cases !Nat.blt n (Nat.pow 2 64) with
                | true => rfl
                | false =>
                  cases refValidInMem (allocRodataMemory m
                    (bytes.map rodataByteToAllocByte) al).1 .shared .str
                    (.slicePtr ⟨some (allocRodataMemory m
                      (bytes.map rodataByteToAllocByte) al).2,
                      UInt64.ofNat off, .isize⟩ (UInt64.ofNat n)) with
                  | error k => rfl
                  | ok _ =>
                    cases !strSliceUtf8InMem (allocRodataMemory m
                      (bytes.map rodataByteToAllocByte) al).1
                      ⟨some (allocRodataMemory m
                        (bytes.map rodataByteToAllocByte) al).2,
                        UInt64.ofNat off, .isize⟩ (UInt64.ofNat n) <;> rfl
            | _ => injection h
      | _ => cases len <;> injection h
    | _ => injection h

theorem unsized_layout {t : MirTy} (h : isUnsizedTy t = true) :
    layoutOfTyV2 t = none := by
  cases t <;> first | rfl | injection h

section
variable {tys : List MirTy} {ls lsP : List LocalSlot} {m mP : MemoryState}
  {k : LocalId} {t t' : MirTy} {o : Option Val} {mp : MemPlace}

/-- Moving a local into memory needs only its type and its value. -/
theorem promote_inv (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some (.immediate o))
    (h : promoteLocalToMemory tys ls m k = .ok (t', mp, lsP, mP)) :
    t' = t ∧ isUnsizedTy t = false ∧
      Trusted.MirSemantics.setElem? ls k (.indirect mp) = some lsP ∧
      ∀ {tys' : List MirTy} {ls' : List LocalSlot} {k' : LocalId},
        Trusted.MirSemantics.getElem? tys' k' = some t →
        Trusted.MirSemantics.getElem? ls' k' = some (.immediate o) →
        ∃ ls'', promoteLocalToMemory tys' ls' m k' = .ok (t, mp, ls'', mP) := by
  have hE : ∀ {tys' : List MirTy} {ls' : List LocalSlot} {k' : LocalId},
      Trusted.MirSemantics.getElem? tys' k' = some t →
      Trusted.MirSemantics.getElem? ls' k' = some (.immediate o) →
      promoteLocalToMemory tys' ls' m k' =
        match layoutOfTyV2 t with
        | none => .error .unsupported
        | some lay =>
          match o with
          | none =>
            match Trusted.MirSemantics.setElem? ls' k'
                (.indirect (allocateStack m lay).2) with
            | some l =>
              .ok (t, (allocateStack m lay).2, l, (allocateStack m lay).1)
            | none => .error .unsupported
          | some v =>
            match storeIndirectV2 (allocateStack m lay).1 t
                (allocateStack m lay).2 v with
            | .error k => .error k
            | .ok m2 =>
              match Trusted.MirSemantics.setElem? ls' k'
                  (.indirect (allocateStack m lay).2) with
              | some l => .ok (t, (allocateStack m lay).2, l, m2)
              | none => .error .unsupported := by
    intro tys' ls' k' h1 h2
    unfold promoteLocalToMemory
    rw [h1, h2]
    dsimp only
    cases layoutOfTyV2 t with
    | none => rfl
    | some lay => cases o <;> rfl
  rw [hE ht hs] at h
  cases hL : layoutOfTyV2 t with
  | none => rw [hL] at h; injection h
  | some lay =>
    have hU : isUnsizedTy t = false := by
      cases hU : isUnsizedTy t with
      | false => rfl
      | true => rw [unsized_layout hU] at hL; injection hL
    rw [hL] at h
    dsimp only at h
    cases o with
    | none =>
      dsimp only at h
      cases hS : Trusted.MirSemantics.setElem? ls k
          (.indirect (allocateStack m lay).2) with
      | none => rw [hS] at h; injection h
      | some l =>
        rw [hS] at h
        injection h with h
        injection h with h1 h2
        injection h2 with h2 h3
        injection h3 with h3 h4
        subst h2
        subst h3
        subst h4
        refine ⟨h1.symm, hU, hS, fun {tys' ls' k'} h5 h6 => ?_⟩
        exact match AutoV2.setElem?_spec
            (.indirect (allocateStack m lay).2) h6 with
        | ⟨l', h7, _⟩ => by
          refine ⟨l', ?_⟩
          rw [hE h5 h6, hL]
          dsimp only
          rw [h7]
    | some v =>
      dsimp only at h
      cases hW : storeIndirectV2 (allocateStack m lay).1 t
          (allocateStack m lay).2 v with
      | error e => rw [hW] at h; injection h
      | ok m2 =>
        rw [hW] at h
        dsimp only at h
        cases hS : Trusted.MirSemantics.setElem? ls k
            (.indirect (allocateStack m lay).2) with
        | none => rw [hS] at h; injection h
        | some l =>
          rw [hS] at h
          injection h with h
          injection h with h1 h2
          injection h2 with h2 h3
          injection h3 with h3 h4
          subst h2
          subst h3
          subst h4
          refine ⟨h1.symm, hU, hS, fun {tys' ls' k'} h5 h6 => ?_⟩
          exact match AutoV2.setElem?_spec
              (.indirect (allocateStack m lay).2) h6 with
          | ⟨l', h7, _⟩ => by
            refine ⟨l', ?_⟩
            rw [hE h5 h6, hL]
            dsimp only
            rw [hW]
            dsimp only
            rw [h7]

theorem resolve_noIndex (tys : List MirTy) (ls : List LocalSlot)
    (m : MemoryState) : ∀ {ps : List ProjectionElem}, noIndex ps = true →
      resolveIndexProjsV2 tys ls m ps = .ok ps
  | [], _ => rfl
  | p :: ps, h => by
    cases p with
    | index l => injection h
    | _ =>
      have ih := resolve_noIndex tys ls m (ps := ps) h
      unfold resolveIndexProjsV2
      rw [ih]
      rfl

theorem placeAddr_promote (tys : List MirTy) (ls : List LocalSlot)
    (m : MemoryState) (k : LocalId) {out : List ProjectionElem}
    (hO : viaPointer out = false) :
    placeAddrV2 tys ls m true k out =
      match promoteLocalToMemory tys ls m k with
      | .error k => .error k
      | .ok (localTy, mplace, locals1, mem1) =>
        match projectMemoryLayoutV2 localTy out with
        | .error _ =>
          match projectMemoryPlaceV2 mem1 mplace.allocId mplace.offset
              localTy [] out with
          | .error k => .error k
          | .ok (leafTy, off) =>
            .ok (leafTy, .mut,
              ⟨some mplace.allocId, UInt64.ofNat off, .isize⟩, locals1, mem1)
        | .ok (leafTy, subOff) =>
          .ok (leafTy, .mut,
            ⟨some mplace.allocId, UInt64.ofNat (mplace.offset + subOff),
              .isize⟩, locals1, mem1) := by
  cases out with
  | nil => rfl
  | cons p rest =>
    cases p with
    | deref => injection hO
    | _ => rfl

/-- The first borrow of a local gives the same reference as a borrow after the
local was moved into memory. -/
theorem ref_promoted (hs : Trusted.MirSemantics.getElem? tys k = some t)
    (hl : Trusted.MirSemantics.getElem? lsP k = some (.indirect mp))
    (hU : isUnsizedTy t = false)
    (hP : promoteLocalToMemory tys ls m k = .ok (t, mp, lsP, mP))
    {ps : List ProjectionElem} (hV : viaPointer ps = false)
    (hN : noIndex ps = true) (d : MirTy) (mu : Mutability)
    (vt : List VTableDesc) :
    evalRefRvalueV2 tys ls m d mu ⟨k, ps⟩ vt =
      evalRefRvalueV2 tys lsP mP d mu ⟨k, ps⟩ vt := by
  have hP' : promoteLocalToMemory tys lsP mP k = .ok (t, mp, lsP, mP) := by
    rw [promote_mem hs hl rfl, hU]
  cases ps with
  | nil =>
    unfold evalRefRvalueV2
    dsimp only
    rw [hP, hP']
  | cons p rest =>
    have h1 : p :: rest ≠ [] := fun hc => by injection hc
    have h2 : p :: rest ≠ [.deref] := by
      intro hc
      injection hc with hc _
      subst hc
      injection hV
    have hA : placeAddrV2 tys ls m true k (p :: rest) =
        placeAddrV2 tys lsP mP true k (p :: rest) := by
      rw [placeAddr_promote _ _ _ _ hV, placeAddr_promote _ _ _ _ hV, hP, hP']
    have hR : ∀ t', isReslice (p :: rest) t' = false := by
      intro t'
      cases p with
      | deref => injection hV
      | _ => cases t' <;> rfl
    rw [evalRef_general h1 h2, evalRef_general h1 h2,
      resolve_noIndex tys ls m hN, resolve_noIndex tys lsP mP hN]
    dsimp only
    rw [hR, hA]
    rfl

end

end Anneal.EquivV2
