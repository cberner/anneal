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
public import Anneal.EquivV2.Discr
public import Anneal.EquivV2.Inv

public section

/-!
# Borrows under a renaming of locals (`Anneal.EquivV2.Borrow`)

A borrow through a pointer, or of a local that already has an address, computes
an address and changes neither the frame nor memory.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- Exchange the slots and the memory in the result of `placeAddrV2`. -/
@[expose] def relistA (ls : List LocalSlot) (m : MemoryState) :
    Except FaultKind
        (MirTy × Mutability × PtrVal × List LocalSlot × MemoryState) →
      Except FaultKind
        (MirTy × Mutability × PtrVal × List LocalSlot × MemoryState)
  | .ok (t, mu, p, _, _) => .ok (t, mu, p, ls, m)
  | .error k => .error k

section
variable {r : Ren} {tys τ : List MirTy} {ls ρ : List LocalSlot}
  {m : MemoryState} {k n : LocalId} {d t : MirTy} {vt : List VTableDesc}
  {s : LocalSlot} {mu : Mutability}

theorem placeAddr_deref
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? τ n = some t)
    (hs' : Trusted.MirSemantics.getElem? ρ n = some s)
    (rest : List ProjectionElem) :
    placeAddrV2 τ ρ m true n (.deref :: rest) =
      relistA ρ m (placeAddrV2 tys ls m true k (.deref :: rest)) := by
  unfold placeAddrV2
  refine Maps.slot ht hs ht' hs'
    (fun _ s _ _ _ h => by induction s <;> first | rfl | exact absurd rfl h)
    (fun _ s _ _ _ h => by induction s <;> first | rfl | exact absurd rfl h) rfl ?_
  cases t with
  | ref mu' pt =>
    refine .anyPtr
      (fun v _ _ _ _ _ h => by cases v <;> first | rfl | injection h)
      (fun v _ _ _ _ _ h => by cases v <;> first | rfl | injection h)
      (fun _ => rfl) rfl (fun p len => ?_) (fun p => ?_) fun _ => rfl
    · cases pt with
      | slice elem => exact .exc3 (fun _ => rfl) fun _ _ _ => rfl
      | _ => rfl
    · refine .ite rfl (.optExc (fun _ => rfl)
        (fun _ _ => .opt rfl fun _ => ?_) fun _ _ _ => .opt rfl fun _ => ?_)
      · dsimp only
        refine .exc2 (fun _ => rfl) fun _ _ => ?_
        dsimp only
        exact .opt rfl fun _ => .ite rfl rfl
      · dsimp only
        exact .opt rfl fun _ => .ite rfl rfl
  | _ => rfl

theorem subslice_deref
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? τ n = some t)
    (hs' : Trusted.MirSemantics.getElem? ρ n = some s)
    (rest : List ProjectionElem) :
    evalSliceSubsliceBorrowV2 τ ρ m true d mu n (.deref :: rest) =
      relistV ρ m
        (evalSliceSubsliceBorrowV2 tys ls m true d mu k (.deref :: rest)) := by
  unfold evalSliceSubsliceBorrowV2
  refine Maps.slot ht hs ht' hs'
    (fun _ s _ _ _ h => by induction s <;> first | rfl | exact absurd rfl h)
    (fun _ s _ _ _ h => by induction s <;> first | rfl | exact absurd rfl h) rfl ?_
  cases t with
  | ref mu' pt =>
    cases pt with
    | slice elem =>
      refine .ite rfl (.ite rfl (.slicePtr
        (fun v _ _ _ _ h => by cases v <;> first | rfl | injection h)
        (fun v _ _ _ _ h => by cases v <;> first | rfl | injection h)
        (fun _ => rfl) rfl
        (fun _ _ => .exc2 (fun _ => rfl) fun _ _ => ?_) fun _ => rfl))
      dsimp only
      exact .exc (fun _ => rfl) fun _ => rfl
    | _ => rfl
  | _ => rfl

/-- `&*p`. -/
theorem ref_deref
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? τ n = some t)
    (hs' : Trusted.MirSemantics.getElem? ρ n = some s) :
    evalRefRvalueV2 τ ρ m d mu ⟨n, [.deref]⟩ vt =
      relistV ρ m (evalRefRvalueV2 tys ls m d mu ⟨k, [.deref]⟩ vt) := by
  unfold evalRefRvalueV2
  dsimp only
  refine Maps.slot ht hs ht' hs'
    (fun _ s _ _ _ h => by induction s <;> first | rfl | exact absurd rfl h)
    (fun _ s _ _ _ h => by induction s <;> first | rfl | exact absurd rfl h) rfl ?_
  cases t with
  | ref mu' pt =>
    refine .ite rfl (.ite rfl (.excOpt (fun _ => rfl) rfl fun _ => ?_))
    dsimp only
    exact .exc (fun _ => rfl) fun _ => rfl
  | _ => rfl

/-- `&raw const (fake) *p`, which only reads the pointer. -/
theorem fake_deref
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? τ n = some t)
    (hs' : Trusted.MirSemantics.getElem? ρ n = some s) :
    evalFakeAddressOfRvalueV2 τ ρ m d ⟨n, [.deref]⟩ vt =
      relistV ρ m (evalFakeAddressOfRvalueV2 tys ls m d ⟨k, [.deref]⟩ vt) := by
  unfold evalFakeAddressOfRvalueV2
  dsimp only
  refine Maps.slot ht hs ht' hs'
    (fun _ s _ _ _ h => by induction s <;> first | rfl | exact absurd rfl h)
    (fun _ s _ _ _ h => by induction s <;> first | rfl | exact absurd rfl h) rfl ?_
  cases t with
  | ref mu' pt =>
    refine .ite rfl (.excOpt (fun _ => rfl) rfl fun _ => ?_)
    dsimp only
    exact .exc (fun _ => rfl) fun _ => rfl
  | rawPtr mu' pt =>
    exact .ite rfl (.excOpt (fun _ => rfl) rfl fun _ => rfl)
  | _ => rfl

/-- A local that already has an address keeps it. -/
theorem promote_mem
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    {mp : MemPlace} (hI : s = .indirect mp) :
    promoteLocalToMemory tys ls m k =
      match isUnsizedTy t with
      | true => .error .unsupported
      | false => .ok (t, mp, ls, m) := by
  subst hI
  unfold promoteLocalToMemory
  rw [ht, hs]
  dsimp only
  induction isUnsizedTy t <;> rfl

/-- `&p` for a local that already has an address. -/
theorem ref_local
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? τ n = some t)
    (hs' : Trusted.MirSemantics.getElem? ρ n = some s)
    {mp : MemPlace} (hI : s = .indirect mp) :
    evalRefRvalueV2 τ ρ m d mu ⟨n, []⟩ vt =
      relistV ρ m (evalRefRvalueV2 tys ls m d mu ⟨k, []⟩ vt) := by
  unfold evalRefRvalueV2
  dsimp only
  rw [promote_mem ht hs hI, promote_mem ht' hs' hI]
  induction isUnsizedTy t with
  | true => rfl
  | false =>
    dsimp only
    induction !MirTy.beq d (.ref mu t) with
    | true => rfl
    | false =>
      induction refValidInMem m mu t
        (.ptr ⟨some mp.allocId, UInt64.ofNat mp.offset, .isize⟩) <;> rfl

theorem placeAddr_local
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? τ n = some t)
    (hs' : Trusted.MirSemantics.getElem? ρ n = some s)
    {mp : MemPlace} (hI : s = .indirect mp)
    {out : List ProjectionElem} (hO : ∀ rest, out ≠ .deref :: rest) :
    placeAddrV2 τ ρ m true n out =
      relistA ρ m (placeAddrV2 tys ls m true k out) := by
  have hE : ∀ (tys : List MirTy) (ls : List LocalSlot) (k : LocalId),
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
    intro tys ls k
    cases out with
    | nil => rfl
    | cons p rest =>
      induction p with
      | deref => exact absurd rfl (hO rest)
      | _ => rfl
  rw [hE, hE, promote_mem ht hs hI, promote_mem ht' hs' hI]
  induction isUnsizedTy t with
  | true => rfl
  | false =>
    dsimp only
    induction projectMemoryLayoutV2 t out with
    | error k =>
      dsimp only
      induction projectMemoryPlaceV2 m mp.allocId mp.offset t [] out with
      | error k' => rfl
      | ok q => exact match q with | (_, _) => rfl
    | ok q => exact match q with | (_, _) => rfl

/-- Whether a projection starts by following a pointer. -/
@[expose] def viaPointer : List ProjectionElem → Bool
  | .deref :: _ => true
  | _ => false

/-- A borrow that does not follow a pointer refers to memory. -/
theorem ref_direct {tys : List MirTy} {ls : List LocalSlot} {m : MemoryState}
    {d : MirTy} {vt : List VTableDesc} {mu : Mutability} {k : LocalId}
    {ps : List ProjectionElem} {x : Val × List LocalSlot × MemoryState}
    (hV : viaPointer ps = false)
    (h : evalRvalueV2 tys ls m d (.ref mu ⟨k, ps⟩) vt = .ok x) :
    evalRefRvalueV2 tys ls m d mu ⟨k, ps⟩ vt = .ok x :=
  match ref_inv h with
  | .inl h => h
  | .inr ⟨hE, _⟩ => by
    subst hE
    injection hV

/-- Whether a borrow reslices a slice. -/
@[expose] noncomputable def isReslice (out : List ProjectionElem) (t : MirTy) : Bool :=
  match out, t with
  | .deref :: .subslice _ _ _ :: more, .ref _ (.slice _) =>
    projsAllSubsliceV2 more
  | _, _ => false

theorem evalRef_general {ps : List ProjectionElem} (h1 : ps ≠ [])
    (h2 : ps ≠ [.deref]) (tys : List MirTy) (ls : List LocalSlot)
    (k : LocalId) :
    evalRefRvalueV2 tys ls m d mu ⟨k, ps⟩ vt =
      match resolveIndexProjsV2 tys ls m ps with
      | .error k => .error k
      | .ok out =>
        let baseTy := (Trusted.MirSemantics.getElem? tys k).getD .unsupported
        if pathIsUnderAlignedV2 baseTy out then .error .unsupported
        else if isReslice out baseTy then
          evalSliceSubsliceBorrowV2 tys ls m true d mu k out
        else if Mutability.beq mu .mut && projsDowncastMutUnsafeV2 baseTy out
          then .error .unsupported
        else
          match placeAddrV2 tys ls m true k out with
          | .error k => .error k
          | .ok (leafTy, srcMut, ptr, locals1, mem1) =>
            if Mutability.beq srcMut .shared && Mutability.beq mu .mut then
              .error .undefined
            else if !MirTy.beq d (.ref mu leafTy) then .error .unsupported
            else
              match refValidInMem mem1 mu leafTy (.ptr ptr) with
              | .error k => .error k
              | .ok () => .ok (.ptr ptr, locals1, mem1) := by
  cases ps with
  | nil => exact absurd rfl h1
  | cons p rest =>
    induction p with
    | deref =>
      cases rest with
      | nil => exact absurd rfl h2
      | cons p' rest' => rfl
    | _ => rfl

theorem ref_general
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? τ n = some t)
    (hs' : Trusted.MirSemantics.getElem? ρ n = some s)
    {ps qs out : List ProjectionElem} (h1 : ps ≠ [])
    (h2 : ps ≠ [.deref]) (h3 : qs ≠ []) (h4 : qs ≠ [.deref])
    (hr : resolveIndexProjsV2 tys ls m ps = .ok out)
    (hr' : resolveIndexProjsV2 τ ρ m qs = .ok out)
    (hB : (∃ rest, out = .deref :: rest) ∨ ∃ mp, s = .indirect mp) :
    evalRefRvalueV2 τ ρ m d mu ⟨n, qs⟩ vt =
      relistV ρ m (evalRefRvalueV2 tys ls m d mu ⟨k, ps⟩ vt) := by
  rw [evalRef_general h1 h2, evalRef_general h3 h4, hr, hr']
  have hD : (some t).getD MirTy.unsupported = t := rfl
  dsimp only
  rw [ht, ht', hD]
  induction pathIsUnderAlignedV2 t out with
  | true => rfl
  | false =>
    induction hR : isReslice out t with
    | true =>
      exact match out, hR with
      | .deref :: rest, _ => subslice_deref ht hs ht' hs' rest
    | false =>
      induction (Mutability.beq mu .mut && projsDowncastMutUnsafeV2 t out) with
      | true => rfl
      | false =>
        have hA : ∀ {τ : List MirTy} {ρ : List LocalSlot} {n : LocalId},
            Trusted.MirSemantics.getElem? τ n = some t →
            Trusted.MirSemantics.getElem? ρ n = some s →
            placeAddrV2 τ ρ m true n out =
              relistA ρ m (placeAddrV2 tys ls m true k out) := by
          intro τ ρ n ht' hs'
          exact match hOut : viaPointer out with
          | true => match out, hOut with
            | .deref :: rest, _ => placeAddr_deref ht hs ht' hs' rest
          | false => by
            exact match hB with
            | .inl ⟨rest, h⟩ => by subst h; injection hOut
            | .inr ⟨mp, h⟩ =>
              placeAddr_local ht hs ht' hs' h
                (fun rest h => by subst h; injection hOut)
        have hSelf := hA ht hs
        rw [hA ht' hs']
        revert hSelf
        induction placeAddrV2 tys ls m true k out with
        | error e => exact fun _ => rfl
        | ok q =>
          intro hSelf
          exact match q, hSelf with
          | (leafTy, srcMut, ptr, l1, m2), hSelf => by
            injection hSelf with hSelf
            injection hSelf with _ hSelf
            injection hSelf with _ hSelf
            injection hSelf with _ hSelf
            injection hSelf with h5 h6
            subst h5
            subst h6
            unfold relistA
            dsimp only
            induction (Mutability.beq srcMut .shared && Mutability.beq mu .mut)
              with
            | true => rfl
            | false =>
              induction !MirTy.beq d (.ref mu leafTy) with
              | true => rfl
              | false => induction refValidInMem _ mu leafTy (.ptr ptr) <;> rfl

end

theorem resolve_deref {tys : List MirTy} {ls : List LocalSlot} {m : MemoryState}
    {ps out : List ProjectionElem}
    (h : resolveIndexProjsV2 tys ls m (.deref :: ps) = .ok out) :
    ∃ rest, out = .deref :: rest := by
  unfold resolveIndexProjsV2 at h
  induction hr : resolveIndexProjsV2 tys ls m ps with
  | error e => rw [hr] at h; injection h
  | ok out' =>
    rw [hr] at h
    injection h with h
    exact ⟨out', h.symm⟩

section
variable {tys : List MirTy} {ls : List LocalSlot} {m : MemoryState}
  {k : LocalId} {d : MirTy} {vt : List VTableDesc} {mu : Mutability}

theorem promote_none
    (h : Trusted.MirSemantics.getElem? tys k = none ∨
      Trusted.MirSemantics.getElem? ls k = none) :
    promoteLocalToMemory tys ls m k = .error .unsupported := by
  unfold promoteLocalToMemory
  induction h with
  | inl h => rw [h]
  | inr h => rw [h]; induction Trusted.MirSemantics.getElem? tys k <;> rfl

theorem placeAddr_none
    (h : Trusted.MirSemantics.getElem? tys k = none ∨
      Trusted.MirSemantics.getElem? ls k = none)
    (out : List ProjectionElem) :
    ∃ e, placeAddrV2 tys ls m true k out = .error e := by
  cases out with
  | nil => unfold placeAddrV2; rw [promote_none h]; exact ⟨_, rfl⟩
  | cons p rest =>
    induction p with
    | deref =>
      unfold placeAddrV2
      induction h with
      | inl h => rw [h]; exact ⟨_, rfl⟩
      | inr h =>
        rw [h]
        induction Trusted.MirSemantics.getElem? tys k <;> exact ⟨_, rfl⟩
    | _ => unfold placeAddrV2; rw [promote_none h]; exact ⟨_, rfl⟩

theorem subslice_none
    (h : Trusted.MirSemantics.getElem? tys k = none ∨
      Trusted.MirSemantics.getElem? ls k = none)
    (out : List ProjectionElem) :
    ∃ e, evalSliceSubsliceBorrowV2 tys ls m true d mu k out = .error e := by
  cases out with
  | nil => exact ⟨_, rfl⟩
  | cons p rest =>
    induction p with
    | deref =>
      unfold evalSliceSubsliceBorrowV2
      induction h with
      | inl h => rw [h]; exact ⟨_, rfl⟩
      | inr h =>
        rw [h]
        induction Trusted.MirSemantics.getElem? tys k <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩

theorem ref_none
    (h : Trusted.MirSemantics.getElem? tys k = none ∨
      Trusted.MirSemantics.getElem? ls k = none)
    (ps : List ProjectionElem) :
    ∃ e, evalRefRvalueV2 tys ls m d mu ⟨k, ps⟩ vt = .error e := by
  have hGen : ps ≠ [] → ps ≠ [.deref] →
      ∃ e, evalRefRvalueV2 tys ls m d mu ⟨k, ps⟩ vt = .error e := by
    intro h1 h2
    rw [evalRef_general h1 h2]
    induction resolveIndexProjsV2 tys ls m ps with
    | error e => exact ⟨_, rfl⟩
    | ok out =>
      dsimp only
      induction pathIsUnderAlignedV2
        ((Trusted.MirSemantics.getElem? tys k).getD .unsupported) out with
      | true => exact ⟨_, rfl⟩
      | false =>
        induction isReslice out
          ((Trusted.MirSemantics.getElem? tys k).getD .unsupported) with
        | true => exact subslice_none h out
        | false =>
          induction (Mutability.beq mu .mut && projsDowncastMutUnsafeV2
            ((Trusted.MirSemantics.getElem? tys k).getD .unsupported) out) with
          | true => exact ⟨_, rfl⟩
          | false =>
            exact match placeAddr_none (m := m) h out with
            | ⟨e, he⟩ => by
              rw [he]
              exact ⟨_, rfl⟩
  cases ps with
  | nil =>
    unfold evalRefRvalueV2
    dsimp only
    rw [promote_none h]
    exact ⟨_, rfl⟩
  | cons p rest =>
    induction p with
    | deref =>
      cases rest with
      | nil =>
        unfold evalRefRvalueV2
        dsimp only
        induction h with
        | inl h => rw [h]; exact ⟨_, rfl⟩
        | inr h =>
          rw [h]
          induction Trusted.MirSemantics.getElem? tys k <;> exact ⟨_, rfl⟩
      | cons p' rest' =>
        exact hGen (fun hc => by cases hc) (fun hc => by cases hc)
    | _ => exact hGen (fun hc => by cases hc) (fun hc => by cases hc)

end

/-- Renaming keeps the shape of a projection. -/
theorem rnProjs_shape {r : Ren} {ps qs : List ProjectionElem}
    (h : rnProjs r ps = some qs) :
    (ps = [] ∧ qs = []) ∨ (ps = [.deref] ∧ qs = [.deref]) ∨
      (ps ≠ [] ∧ ps ≠ [.deref] ∧ qs ≠ [] ∧ qs ≠ [.deref]) := by
  cases ps with
  | nil => injection h with h; exact .inl ⟨rfl, h.symm⟩
  | cons p ps =>
    exact match rnProjs_cons h with
    | ⟨qs', hq, .inr ⟨l, n, hp, _, he⟩⟩ => by
      subst hp
      subst he
      exact .inr (.inr ⟨fun hc => (by cases hc), fun hc => (by cases hc),
        fun hc => (by cases hc), fun hc => (by cases hc)⟩)
    | ⟨qs', hq, .inl ⟨_, he⟩⟩ => by
      subst he
      cases ps with
      | nil =>
        injection hq with hq
        subst hq
        induction p with
        | deref => exact .inr (.inl ⟨rfl, rfl⟩)
        | _ =>
          exact .inr (.inr ⟨fun hc => (by cases hc), fun hc => (by cases hc),
            fun hc => (by cases hc), fun hc => (by cases hc)⟩)
      | cons p' ps' =>
        have hne : ∀ p2 : ProjectionElem, p :: qs' ≠ [p2] := by
          intro p2 hc
          injection hc with _ hc
          subst hc
          exact match rnProjs_cons hq with
          | ⟨_, _, .inl ⟨_, he⟩⟩ => nomatch he
          | ⟨_, _, .inr ⟨_, _, _, _, he⟩⟩ => nomatch he
        exact .inr (.inr ⟨fun hc => (by cases hc), fun hc => (by cases hc),
          fun hc => (by injection hc), hne _⟩)

/-- A borrow through a pointer, or of a local that already has an address. -/
theorem ref_rn {r : Ren} {tys τ : List MirTy} {ls ρ : List LocalSlot}
    {m : MemoryState} {d : MirTy} {vt : List VTableDesc} {mu : Mutability}
    (hS : Sees r tys ls τ ρ) {pl pl' : Place} (hp : rnPlace r pl = some pl')
    (hB : (viaPointer pl.projection || r.mem pl.localId) = true)
    {v : Val} {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalRvalueV2 tys ls m d (.ref mu pl) vt = .ok (v, ls1, m1)) :
    m1 = m ∧ Moved [] ls ls1 ∧
      evalRvalueV2 τ ρ m d (.ref mu pl') vt = .ok (v, ρ, m) := by
  exact match pl, rnPlace_inv hp with
  | ⟨k, ps⟩, ⟨n, qs, hpl, hn, hq⟩ => by
    subst hpl
    dsimp only at hn hq hB
    induction ref_inv he with
    | inr hL =>
      exact match hL with
      | ⟨hP, hD, ht, s, u, hs, hr, hE⟩ => by
        subst hP
        subst hD
        injection hE with h1 hE
        injection hE with h2 h3
        subst h1
        subst h2
        subst h3
        injection hq with hq
        subst hq
        exact ⟨rfl, .none _, location_eval (hS.ty hn ht) (hS.slot hn hs) hr⟩
    | inl he' =>
    have hSelfQ := (rnProjs_self (T := fun _ => none) (i := fun _ => false)
      (j := fun _ => false) hq).1
    have hMain : ∀ {r' : Ren} {τ : List MirTy} {ρ : List LocalSlot}
        {n : LocalId} {qs : List ProjectionElem}, Sees r' tys ls τ ρ →
        r'.name k = some n → rnProjs r' ps = some qs →
        evalRefRvalueV2 τ ρ m d mu ⟨n, qs⟩ vt = relistV ρ m (.ok (v, ls1, m1)) := by
      intro r' τ ρ n qs hS' hn hq
      rw [← he']
      induction ht : Trusted.MirSemantics.getElem? tys k with
      | none =>
        exact match ref_none (ls := ls) (m := m) (d := d) (vt := vt)
            (mu := mu) (.inl ht) ps with
        | ⟨e, h⟩ => by rw [h] at he'; injection he'
      | some t =>
        induction hs : Trusted.MirSemantics.getElem? ls k with
        | none =>
          exact match ref_none (tys := tys) (m := m) (d := d) (vt := vt)
              (mu := mu) (.inr hs) ps with
          | ⟨e, h⟩ => by rw [h] at he'; injection he'
        | some s =>
          have ht' := hS'.ty hn ht
          have hs' := hS'.slot hn hs
          exact match rnProjs_shape hq with
          | .inl ⟨h1, h2⟩ => by
            subst h1
            subst h2
            exact match hS.mem hB with
            | ⟨mp, hmp⟩ => by
              rw [hs] at hmp
              injection hmp with hmp
              exact ref_local ht hs ht' hs' hmp
          | .inr (.inl ⟨h1, h2⟩) => by
            subst h1
            subst h2
            exact ref_deref ht hs ht' hs'
          | .inr (.inr ⟨h1, h2, h3, h4⟩) => by
            induction hr : resolveIndexProjsV2 tys ls m ps with
            | error e =>
              rw [evalRef_general h1 h2, hr] at he'
              injection he'
            | ok out =>
              refine ref_general ht hs ht' hs' h1 h2 h3 h4 hr
                (resolve_rn hS' hq hr) ?_
              induction hV : viaPointer ps with
              | true =>
                exact match ps, hV with
                | .deref :: _, _ => .inl (resolve_deref hr)
              | false =>
                rw [hV] at hB
                exact match hS.mem hB with
                | ⟨mp, hmp⟩ => by
                  rw [hs] at hmp
                  injection hmp with hmp
                  exact .inr ⟨mp, hmp⟩
    have hOwn := hMain (Sees.self (fun h => by cases h) (fun h => by cases h)
      fun h => by injection h) rfl hSelfQ
    rw [he'] at hOwn
    injection hOwn with hOwn
    injection hOwn with _ hOwn
    injection hOwn with h1 h2
    subst h1
    subst h2
    exact ⟨rfl, .none _, ref_lift (hMain hS hn hq)⟩

/-- A renamed `&raw const (fake) *p`. -/
theorem fake_rn {r : Ren} {tys τ : List MirTy} {ls ρ : List LocalSlot}
    {m : MemoryState} {d : MirTy} {vt : List VTableDesc}
    (hS : Sees r tys ls τ ρ) {k n : LocalId} (hn : r.name k = some n) {v : Val}
    {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalRvalueV2 tys ls m d (.fakeAddressOf ⟨k, [.deref]⟩) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved [] ls ls1 ∧
      evalRvalueV2 τ ρ m d (.fakeAddressOf ⟨n, [.deref]⟩) vt =
        .ok (v, ρ, m) := by
  have he' : evalFakeAddressOfRvalueV2 tys ls m d ⟨k, [.deref]⟩ vt =
    .ok (v, ls1, m1) := he
  induction ht : Trusted.MirSemantics.getElem? tys k with
  | none =>
    unfold evalFakeAddressOfRvalueV2 at he'
    dsimp only at he'
    rw [ht] at he'
    injection he'
  | some t =>
    induction hs : Trusted.MirSemantics.getElem? ls k with
    | none =>
      unfold evalFakeAddressOfRvalueV2 at he'
      dsimp only at he'
      rw [ht, hs] at he'
      injection he'
    | some s =>
      have hOwn := fake_deref (m := m) (d := d) (vt := vt) ht hs ht hs
      have hNew := fake_deref (m := m) (d := d) (vt := vt) ht hs (hS.ty hn ht)
        (hS.slot hn hs)
      rw [he'] at hOwn hNew
      injection hOwn with hOwn
      injection hOwn with _ hOwn
      injection hOwn with h1 h2
      subst h1
      subst h2
      exact ⟨rfl, .none _, hNew⟩

end Anneal.EquivV2
