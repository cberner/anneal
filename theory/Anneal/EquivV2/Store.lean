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
public import Anneal.AutoV2.Follow
public import Anneal.EquivV2.Borrow
public import Anneal.EquivV2.Inv

public section

/-!
# Writes to memory under a renaming of locals (`Anneal.EquivV2.Store`)

A place behind a pointer, or in a local that has an address, is written in
memory. The write is the same for a renamed place.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- Exchange the slots in the result of a write. -/
@[expose] def relistW (ls : List LocalSlot) :
    Except FaultKind (List LocalSlot × MemoryState) →
      Except FaultKind (List LocalSlot × MemoryState)
  | .ok (_, m) => .ok (ls, m)
  | .error k => .error k

/-- Whether a resolved destination names no local. -/
@[expose] def inMemory : PlaceDestV2 → Bool
  | .local _ | .localProj _ _ _ => false
  | _ => true

section
variable (ls ρ : List LocalSlot) (m : MemoryState)

theorem write_relist {dest : PlaceDestV2} (h : inMemory dest = true)
    (d : MirTy) (v : Val) :
    writePlaceDestV2 ρ m dest d v =
      relistW ρ (writePlaceDestV2 ls m dest d v) := by
  unfold writePlaceDestV2
  induction !checkValV2 v d with
  | true => rfl
  | false =>
    induction dest with
    | «local» _ => injection h
    | localProj _ _ _ => injection h
    | deref pt lay pv =>
      dsimp only
      induction pv.allocId with
      | none =>
        dsimp only
        induction (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat
              (Nat.pow 2 lay.alignLog2)) 0) with
        | true => rfl
        | false =>
          induction encodeValV2 profileV2TargetEndian pt v with
          | error e => rfl
          | ok bs => induction bs <;> rfl
      | some aid =>
        dsimp only
        induction findAllocation aid m.allocations with
        | none => rfl
        | some a =>
          dsimp only
          induction (Nat.blt 0 lay.size &&
              (!a.live || !Mutability.beq a.mutability .mut)) with
          | true => rfl
          | false =>
            induction storeIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ v <;> rfl
    | indirectProj lt mp off =>
      dsimp only
      induction storeIndirectV2 m lt ⟨mp.allocId, mp.offset + off⟩ v <;> rfl
    | indirectProjAt lt mp off al =>
      dsimp only
      induction storeIndirectAtV2 m lt ⟨mp.allocId, mp.offset + off⟩ al v <;> rfl
    | derefProjected pt lay lt off pv =>
      dsimp only
      induction pv.allocId with
      | none =>
        dsimp only
        induction (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat
              (Nat.pow 2 lay.alignLog2)) 0) with
        | true => rfl
        | false =>
          induction encodeValV2 profileV2TargetEndian lt v with
          | error e => rfl
          | ok bs => induction bs <;> rfl
      | some aid =>
        dsimp only
        induction findAllocation aid m.allocations with
        | none => rfl
        | some a =>
          dsimp only
          induction (!a.live || !isInBounds a pv.offsetBytes.toNat lay.size ||
              !isAligned a pv.offsetBytes.toNat lay.alignLog2) with
          | true => rfl
          | false =>
            induction storeIndirectV2 m lt ⟨aid, pv.offsetBytes.toNat + off⟩ v
              <;> rfl
    | derefProjectedAt pt lay lt off al pv =>
      dsimp only
      induction pv.allocId with
      | none =>
        dsimp only
        induction (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat
              (Nat.pow 2 lay.alignLog2)) 0) with
        | true => rfl
        | false =>
          induction encodeValV2 profileV2TargetEndian lt v with
          | error e => rfl
          | ok bs => induction bs <;> rfl
      | some aid =>
        dsimp only
        induction findAllocation aid m.allocations with
        | none => rfl
        | some a =>
          dsimp only
          induction (!a.live || !isInBounds a pv.offsetBytes.toNat lay.size ||
              !isAligned a pv.offsetBytes.toNat lay.alignLog2) with
          | true => rfl
          | false =>
            induction storeIndirectAtV2 m lt ⟨aid, pv.offsetBytes.toNat + off⟩
              al v <;> rfl
    | derefSlice lt aid off =>
      dsimp only
      induction findAllocation aid m.allocations with
      | none => rfl
      | some a =>
        dsimp only
        induction !a.live with
        | true => rfl
        | false => induction storeIndirectV2 m lt ⟨aid, off⟩ v <;> rfl
    | derefSliceAt lt aid off al =>
      dsimp only
      induction findAllocation aid m.allocations with
      | none => rfl
      | some a =>
        dsimp only
        induction !a.live with
        | true => rfl
        | false => induction storeIndirectAtV2 m lt ⟨aid, off⟩ al v <;> rfl

end

section
variable {tys : List MirTy} {ls : List LocalSlot} {m : MemoryState}
  {k : LocalId} {d t : MirTy} {s : LocalSlot} {dest : PlaceDestV2}

/-- A place that starts with the pointer in a local is written in memory. -/
theorem dest_via {ps es : List ProjectionElem}
    (hr : resolveIndexProjsV2 tys ls m ps = .ok (.deref :: es))
    (hp : ps ≠ []) :
    Gives (fun dest => inMemory dest = true)
      (resolvePlaceDestV2 tys ls m ⟨k, ps⟩ d) := by
  induction ps with
  | nil => exact absurd rfl hp
  | cons p0 ps0 =>
    unfold resolvePlaceDestV2
    dsimp only
    rw [hr]
    induction es with
    | nil =>
      refine .slot (fun t s _ _ _ h => by
          induction s <;> first | rfl | exact absurd rfl h)
        (fun _ => .error) (fun _ => .error) (fun _ => .error) fun t s => ?_
      cases t with
      | ref mu pt | rawPtr mu pt =>
        exact .ite .error (.ite .error (.opt .error fun _ => .ptr
          (fun v _ _ _ _ h => by cases v <;> first | rfl | injection h)
          (fun _ => .error) .error (fun _ => .ok rfl) fun _ => .error))
      | _ => exact .error
    | cons e es =>
      refine .slot (fun t s _ _ _ h => by
          induction s <;> first | rfl | exact absurd rfl h)
        (fun _ => .error) (fun _ => .error) (fun _ => .error) fun t s => ?_
      cases t with
      | ref mu pt | rawPtr mu pt =>
        refine .ite (.ite .error ?_) (.ite .error (.optExc (fun _ => .error)
          (fun _ _ => .error) fun _ _ _ => .ite .error (.ptr
            (fun v _ _ _ _ h => by cases v <;> first | rfl | injection h)
            (fun _ => .error) .error (fun _ => .opt (.ok rfl) fun _ => .ok rfl)
            fun _ => .error)))
        cases pt with
        | slice elem =>
          refine .slicePtr (fun v _ _ _ _ h => by
              cases v <;> first | rfl | injection h)
            (fun _ => .error) .error (fun _ _ => .exc3 (fun _ => .error)
              fun _ _ _ => .ite .error ?_) fun _ => .error
          induction es with
          | nil => exact .ok rfl
          | cons _ _ => exact .opt (.ok rfl) fun _ => .ok rfl
        | _ => exact .error
      | _ => exact .error

/-- A place in a local that has an address is written in memory. -/
theorem dest_field {ps out : List ProjectionElem} {mp : MemPlace}
    (hr : resolveIndexProjsV2 tys ls m ps = .ok out)
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some (.indirect mp))
    (hp : ps ≠ []) (hO : out ≠ []) (hD : viaPointer out = false) :
    Gives (fun dest => inMemory dest = true)
      (resolvePlaceDestV2 tys ls m ⟨k, ps⟩ d) := by
  induction ps with
  | nil => exact absurd rfl hp
  | cons p0 ps0 =>
    have hE : resolvePlaceDestV2 tys ls m ⟨k, p0 :: ps0⟩ d =
        match projectMemoryLayoutV2 t out with
        | .error k => .error k
        | .ok (leafTy, subOff) =>
          if !MirTy.beq leafTy d then .error .unsupported
          else
            match underAlignedPlaceAlignV2 t out with
            | some al => .ok (.indirectProjAt leafTy mp subOff al)
            | none => .ok (.indirectProj leafTy mp subOff) := by
      unfold resolvePlaceDestV2
      dsimp only
      rw [hr]
      induction out with
      | nil => exact absurd rfl hO
      | cons q qs =>
        induction q with
        | deref => injection hD
        | _ => dsimp only; rw [ht, hs]; rfl
    rw [hE]
    exact .exc2 (fun _ => .error) fun _ _ => .ite .error
      (.opt (.ok rfl) fun _ => .ok rfl)

/-- Only an existing local has places other than itself. -/
theorem dest_local {ps out : List ProjectionElem}
    (hr : resolveIndexProjsV2 tys ls m ps = .ok out) (hp : ps ≠ [])
    (hO : out ≠ []) :
    Gives (fun _ => ∃ t s, Trusted.MirSemantics.getElem? tys k = some t ∧
        Trusted.MirSemantics.getElem? ls k = some s)
      (resolvePlaceDestV2 tys ls m ⟨k, ps⟩ d) := by
  induction ps with
  | nil => exact absurd rfl hp
  | cons p0 ps0 =>
    induction ht : Trusted.MirSemantics.getElem? tys k with
    | some t =>
      induction hs : Trusted.MirSemantics.getElem? ls k with
      | some s => exact .const ⟨t, s, rfl, rfl⟩
      | none =>
        unfold resolvePlaceDestV2
        dsimp only
        rw [hr, ht, hs]
        induction out with
        | nil => exact absurd rfl hO
        | cons q qs =>
          induction q with
          | deref => induction qs <;> exact .error
          | _ => exact .error
    | none =>
      unfold resolvePlaceDestV2
      dsimp only
      rw [hr, ht]
      induction out with
      | nil => exact absurd rfl hO
      | cons q qs =>
        induction q with
        | deref => induction qs <;> exact .error
        | _ => exact .error

end

theorem resolve_ne_nil {tys : List MirTy} {ls : List LocalSlot}
    {m : MemoryState} {p : ProjectionElem} {ps out : List ProjectionElem}
    (h : resolveIndexProjsV2 tys ls m (p :: ps) = .ok out) : out ≠ [] := by
  intro hc
  subst hc
  have hCons : ∀ {q : ProjectionElem},
      consResolvedProjV2 q (resolveIndexProjsV2 tys ls m ps) = .ok [] →
        False := by
    intro q h
    induction hr : resolveIndexProjsV2 tys ls m ps with
    | error e => rw [hr] at h; injection h
    | ok o => rw [hr] at h; injection h with h; injection h
  induction p with
  | index l =>
    unfold resolveIndexProjsV2 at h
    induction hi : readIndexLocalV2 tys ls m l with
    | error e => rw [hi] at h; injection h
    | ok i => rw [hi] at h; exact hCons h
  | _ => exact hCons h

/-- The destination of a write to memory, for a renamed place. -/
theorem dest_rn {r : Ren} {tys τ : List MirTy} {ls ρ : List LocalSlot}
    {m : MemoryState} (hS : Sees r tys ls τ ρ) {k n : LocalId}
    {ps qs : List ProjectionElem} (hn : r.name k = some n)
    (hq : rnProjs r ps = some qs)
    (hB : (viaPointer ps || r.mem k) = true) {d : MirTy} {dest : PlaceDestV2}
    (h : resolvePlaceDestV2 tys ls m ⟨k, ps⟩ d = .ok dest) :
    (ps = [] ∧ qs = [] ∧ dest = .local k) ∨
      (inMemory dest = true ∧
        resolvePlaceDestV2 τ ρ m ⟨n, qs⟩ d = .ok dest) := by
  induction ps with
  | nil =>
    injection hq with hq
    injection h with h
    exact .inl ⟨rfl, hq.symm, h.symm⟩
  | cons p ps =>
    refine .inr ?_
    have hne : p :: ps ≠ [] := fun hc => by injection hc
    have hqn : qs ≠ [] := by
      exact match rnProjs_shape hq with
      | .inl ⟨h1, _⟩ => absurd h1 hne
      | .inr (.inl ⟨_, h2⟩) => by subst h2; exact fun hc => by injection hc
      | .inr (.inr ⟨_, _, h3, _⟩) => h3
    induction hr : resolveIndexProjsV2 tys ls m (p :: ps) with
    | error e =>
      unfold resolvePlaceDestV2 at h
      dsimp only at h
      rw [hr] at h
      injection h
    | ok out =>
      have hO := resolve_ne_nil hr
      have hr' := resolve_rn hS hq hr
      exact match dest_local hr hne hO _ h with
      | ⟨t, s, ht, hs⟩ => by
        have ht' := hS.ty hn ht
        have hs' := hS.slot hn hs
        have hMem : viaPointer out = false → r.mem k = true := by
          intro hV
          induction hP : viaPointer (p :: ps) with
          | false => rw [hP] at hB; exact hB
          | true =>
            exact match p, ps, hP, hr with
            | .deref, _, _, hr => by
              exact match resolve_deref hr with
              | ⟨_, he⟩ => by subst he; injection hV
        refine ⟨?_, ?_⟩
        · induction hV : viaPointer out with
          | true =>
            exact match out, hV with
            | .deref :: _, _ => dest_via hr hne _ h
          | false =>
            exact match hS.mem (hMem hV) with
            | ⟨mp, hmp⟩ => dest_field hr ht hmp hne hO hV _ h
        · rw [← h]
          induction qs with
          | nil => exact absurd rfl hqn
          | cons q qs =>
            unfold resolvePlaceDestV2
            dsimp only
            rw [hr, hr']
            induction hV : viaPointer out with
            | true =>
              exact match out, hV with
              | [.deref], _ => by dsimp only; rw [ht, hs, ht', hs']
              | .deref :: _ :: _, _ => by dsimp only; rw [ht, hs, ht', hs']
            | false =>
              exact match hS.mem (hMem hV) with
              | ⟨mp, hmp⟩ => by
                rw [hs] at hmp
                injection hmp with hmp
                subst hmp
                induction out with
                | nil => exact absurd rfl hO
                | cons o os =>
                  induction o with
                  | deref => injection hV
                  | _ => dsimp only; rw [ht, hs, ht', hs']

end Anneal.EquivV2
