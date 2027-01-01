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
public import Anneal.AutoV2.Memory
public import Anneal.EquivV2.Alloc
public import Anneal.EquivV2.Relist
public import Anneal.EquivV2.Table

public section

/-!
# Loads that read one allocation (`Anneal.EquivV2.Loads`)

A field that is read through a reference has the same value as before if the
allocation that the reference points into did not change.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- Whether `(*x).ps`, where `x` refers to a `pt`, is read from the allocation
of `x` alone. A reference is not, because a read checks what it points to. -/
@[expose] noncomputable def readsPointee (pt : MirTy)
    (ps : List ProjectionElem) : Bool :=
  (noIndex ps && !isUnsizedTy pt) &&
    match ps with
    | [] => match pt with | .ref _ _ => false | _ => true
    | _ :: _ =>
      match projectMemoryLayoutV2 pt ps with
      | .ok _ => true
      | .error _ => false

section
variable {m m' : MemoryState} {a : AllocId} {o : Nat} {pt : MirTy}
  {ps : List ProjectionElem}

theorem readBytes_local (h : look m' a = look m a) (n al : Nat) :
    readBytes m' ⟨a, o⟩ n al = readBytes m ⟨a, o⟩ n al := by
  have h : findAllocation a m'.allocations = findAllocation a m.allocations := h
  unfold readBytes
  dsimp only
  rw [h]

theorem loadIndirect_local (h : look m' a = look m a) (t : MirTy) :
    loadIndirectV2 m' t ⟨a, o⟩ = loadIndirectV2 m t ⟨a, o⟩ := by
  unfold loadIndirectV2
  cases layoutOfTyV2 t with
  | none => rfl
  | some lay => dsimp only; rw [readBytes_local h]

theorem loadPlaceLeaf_local (h : look m' a = look m a) (base leaf : MirTy) :
    loadPlaceLeafAtV2 m' base ps leaf ⟨a, o⟩ =
      loadPlaceLeafAtV2 m base ps leaf ⟨a, o⟩ := by
  unfold loadPlaceLeafAtV2 loadIndirectAtV2
  cases underAlignedPlaceAlignV2 base ps with
  | none => exact loadIndirect_local h leaf
  | some al =>
    dsimp only
    cases layoutOfTyV2 leaf with
    | none => rfl
    | some lay => dsimp only; rw [readBytes_local h]

theorem derefProjected_local {ρ : List LocalSlot} {q : MirTy × Nat} {w : Val}
    (hU : isUnsizedTy pt = false) (hP : projectMemoryLayoutV2 pt ps = .ok q)
    (h : ∀ {a}, homeOf w = some a → look m' a = look m a) :
    readDerefProjectedV2 ρ m' true pt (.immediate (some w)) ps =
      relist ρ m' (readDerefProjectedV2 ρ m true pt (.immediate (some w))
        ps) := by
  unfold readDerefProjectedV2
  rw [hU]
  dsimp only
  cases layoutOfTyV2 pt with
  | none => rfl
  | some ptLay =>
    dsimp only
    cases w with
    | ptr p =>
      dsimp only
      rw [hP]
      exact match q with
      | (leaf, off) => by
        dsimp only
        cases layoutOfTyV2 leaf with
        | none => rfl
        | some leafLay =>
          dsimp only
          cases hp : p.allocId with
          | none =>
            dsimp only
            cases (!Nat.beq (Nat.mod p.offsetBytes.toNat
                  (Nat.pow 2 ptLay.alignLog2)) 0 ||
                (true && (Nat.beq p.offsetBytes.toNat 0 ||
                  Nat.blt 0 ptLay.size)) ||
                Nat.blt 0 off ||
                (!Nat.blt (p.offsetBytes.toNat + off) (Nat.pow 2 64) ||
                  Nat.beq (p.offsetBytes.toNat + off) 0 ||
                  Nat.blt 0 leafLay.size)) with
            | true => rfl
            | false => cases decodeValV2 profileV2TargetEndian leaf [] <;> rfl
          | some a =>
            have hL : look m' a = look m a := h hp
            have hF : findAllocation a m'.allocations =
              findAllocation a m.allocations := hL
            dsimp only
            rw [hF]
            cases findAllocation a m.allocations with
            | none => rfl
            | some al =>
              dsimp only
              cases (!isAligned al p.offsetBytes.toNat ptLay.alignLog2 ||
                (true && (!al.live ||
                  !isInBounds al p.offsetBytes.toNat ptLay.size)) ||
                (!true && Nat.blt 0 leafLay.size && !al.live) ||
                !Nat.blt (p.offsetBytes.toNat + off) (Nat.pow 2 64)) with
              | true => rfl
              | false =>
                rw [loadPlaceLeaf_local hL]
                cases loadPlaceLeafAtV2 m (.rawPtr .shared pt) (.deref :: ps)
                  leaf ⟨a, p.offsetBytes.toNat + off⟩ <;> rfl
    | _ => rfl

/-- `readsPointee` is right. -/
theorem readPlace_local {τ : List MirTy} {ρ : List LocalSlot} {x : LocalId}
    {mu : Mutability} {w : Val}
    (ht : Trusted.MirSemantics.getElem? τ x = some (.ref mu pt))
    (hs : Trusted.MirSemantics.getElem? ρ x = some (.immediate (some w)))
    (hK : readsPointee pt ps = true)
    (h : ∀ {a}, homeOf w = some a → look m' a = look m a) :
    readPlaceV2 τ ρ m' false ⟨x, .deref :: ps⟩ =
      relist ρ m' (readPlaceV2 τ ρ m false ⟨x, .deref :: ps⟩) := by
  unfold readsPointee at hK
  have hN := bool_and_left (bool_and_left hK)
  have hU := bool_not_true_eq_false (bool_and_right (bool_and_left hK))
  have hK := bool_and_right hK
  cases ps with
  | cons p qs =>
    have hR : ∀ m₀ : MemoryState,
        readPlaceV2 τ ρ m₀ false ⟨x, .deref :: p :: qs⟩ =
          readDerefProjectedV2 ρ m₀ true pt (.immediate (some w)) (p :: qs) := by
      intro m₀
      unfold readPlaceV2
      dsimp only
      rw [ht, hs]
      dsimp only
      rw [resolve_noIndex τ ρ m₀ hN]
      rfl
    rw [hR, hR]
    cases hP : projectMemoryLayoutV2 pt (p :: qs) with
    | error k => rw [hP] at hK; injection hK
    | ok q => exact derefProjected_local hU hP h
  | nil =>
    unfold readPlaceV2
    dsimp only
    rw [ht, hs]
    dsimp only
    rw [hU]
    cases layoutOfTyV2 pt with
    | none => rfl
    | some lay =>
      dsimp only
      cases w with
      | ptr p =>
        dsimp only
        cases hp : p.allocId with
        | none =>
          dsimp only
          cases (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
              !Nat.beq (Nat.mod p.offsetBytes.toNat
                (Nat.pow 2 lay.alignLog2)) 0) with
          | true => rfl
          | false => cases decodeValV2 profileV2TargetEndian pt [] <;> rfl
        | some a =>
          dsimp only
          rw [loadIndirect_local (h hp)]
          cases loadIndirectV2 m pt ⟨a, p.offsetBytes.toNat⟩ with
          | error k => rfl
          | ok o =>
            cases pt with
            | ref m2 p2 => injection hK
            | _ => rfl
      | _ => rfl

/-- A right-hand side that reads one allocation has the same value as long as
the allocation does not change. -/
theorem use_local {vt : List VTableDesc} {τ : List MirTy} {ρ : List LocalSlot}
    {x : LocalId} {mu : Mutability} {w v : Val} {d : MirTy}
    (ht : Trusted.MirSemantics.getElem? τ x = some (.ref mu pt))
    (hs : Trusted.MirSemantics.getElem? ρ x = some (.immediate (some w)))
    (hK : readsPointee pt ps = true)
    (h : ∀ {a}, homeOf w = some a → look m' a = look m a)
    (he : evalRvalueV2 τ ρ m d (.use (.copy ⟨x, .deref :: ps⟩)) vt =
      .ok (v, ρ, m)) :
    evalRvalueV2 τ ρ m' d (.use (.copy ⟨x, .deref :: ps⟩)) vt =
      .ok (v, ρ, m') := by
  have hE := readPlace_local ht hs hK h
  have hO : ∀ m₀ : MemoryState,
      evalOperandToSlotV2 τ ρ m₀ (.copy ⟨x, .deref :: ps⟩) =
        readPlaceV2 τ ρ m₀ false ⟨x, .deref :: ps⟩ := fun _ => rfl
  revert he
  unfold evalRvalueV2
  dsimp only
  rw [hO, hO, hE]
  cases readPlaceV2 τ ρ m false ⟨x, .deref :: ps⟩ with
  | error k => exact fun he => (by injection he)
  | ok q =>
    exact match q with
    | (t, o, l, mm) => by
      unfold relist
      dsimp only
      cases !MirTy.beq t d with
      | true => exact fun he => (by injection he)
      | false =>
        cases o with
        | none => exact fun he => (by injection he)
        | some v' =>
          intro he
          injection he with he
          injection he with he _
          subst he
          rfl

end

end Anneal.EquivV2
