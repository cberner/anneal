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
public import Anneal.AutoV2.Lists
public import Anneal.EquivV2.Relist

public section

/-!
# Places under a renaming of locals (`Anneal.EquivV2.Rename`)

Two bodies number their locals differently. `Ren` maps the locals of a frame to
entries of another list of slots. If reading a place succeeds in the frame, then
reading the renamed place in the other list gives the same value.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- What the comparison knows about the locals of a frame: their new names and
types, the locals that are not in memory, those that hold nothing after a move,
and the locals that were moved into memory. -/
structure Ren where
  name : LocalId → Option LocalId
  tyOf : LocalId → Option MirTy
  imm : LocalId → Bool
  mayMove : LocalId → Bool
  mem : LocalId → Bool

/-- Whether local `k` is one of `js`. -/
@[expose] def isIn (k : LocalId) : List LocalId → Bool
  | [] => false
  | j :: js => match Nat.beq k j with | true => true | false => isIn k js

/-- Forget the locals `js`, whose values were moved out. -/
@[expose] def Ren.drop (r : Ren) (js : List LocalId) : Ren where
  name k := match isIn k js with | true => none | false => r.name k
  tyOf := r.tyOf
  imm k := match isIn k js with | true => false | false => r.imm k
  mayMove k := match isIn k js with | true => false | false => r.mayMove k
  mem k := match isIn k js with | true => false | false => r.mem k

/-- Every local keeps its name, and none is moved. -/
@[expose] def Ren.self (tyOf : LocalId → Option MirTy)
    (imm mem : LocalId → Bool) : Ren :=
  ⟨some, tyOf, imm, fun _ => false, mem⟩

/-- The named locals of a frame have the same types and slots under their new
names. -/
structure Sees (r : Ren) (tys : List MirTy) (ls : List LocalSlot)
    (τ : List MirTy) (ρ : List LocalSlot) : Prop where
  ty : ∀ {k n : LocalId} {t : MirTy}, r.name k = some n →
    Trusted.MirSemantics.getElem? tys k = some t →
    Trusted.MirSemantics.getElem? τ n = some t
  slot : ∀ {k n : LocalId} {s : LocalSlot}, r.name k = some n →
    Trusted.MirSemantics.getElem? ls k = some s →
    Trusted.MirSemantics.getElem? ρ n = some s
  tyOf : ∀ {j : LocalId} {t : MirTy}, r.tyOf j = some t →
    Trusted.MirSemantics.getElem? tys j = some t
  imm : ∀ {j : LocalId}, r.imm j = true → ∀ p : MemPlace,
    Trusted.MirSemantics.getElem? ls j ≠ some (.indirect p)
  move : ∀ {j : LocalId}, r.mayMove j = true → r.imm j = true ∧
    ∃ t : MirTy, Trusted.MirSemantics.getElem? tys j = some t ∧
      liveUninitSlot t = .immediate none ∧ isSupportedV2LocalTy t = true
  mem : ∀ {j : LocalId}, r.mem j = true → ∃ p : MemPlace,
    Trusted.MirSemantics.getElem? ls j = some (.indirect p)

/-- A local that holds a value is not in memory. -/
theorem not_mem {ls : List LocalSlot} {j : LocalId} {o : Option Val}
    (h : Trusted.MirSemantics.getElem? ls j = some (.immediate o))
    (p : MemPlace) :
    Trusted.MirSemantics.getElem? ls j ≠ some (.indirect p) := by
  intro hc
  rw [h] at hc
  injection hc with hc; injection hc

theorem Sees.self {tyOf : LocalId → Option MirTy} {imm mem : LocalId → Bool}
    {tys : List MirTy} {ls : List LocalSlot}
    (hT : ∀ {j : LocalId} {t : MirTy}, tyOf j = some t →
      Trusted.MirSemantics.getElem? tys j = some t)
    (h : ∀ {j : LocalId}, imm j = true → ∀ p : MemPlace,
      Trusted.MirSemantics.getElem? ls j ≠ some (.indirect p))
    (hM : ∀ {j : LocalId}, mem j = true → ∃ p : MemPlace,
      Trusted.MirSemantics.getElem? ls j = some (.indirect p)) :
    Sees (.self tyOf imm mem) tys ls tys ls where
  ty h ht := by injection h with h; subst h; exact ht
  slot h hs := by injection h with h; subst h; exact hs
  tyOf := hT
  imm := h
  move h := by injection h
  mem := hM

/-- Whether a projection reads no index local. -/
@[expose] def noIndex : List ProjectionElem → Bool
  | [] => true
  | .index _ :: _ => false
  | _ :: ps => noIndex ps

/-- Rename the index locals of a projection. An index behind an enum variant is
not supported. -/
@[expose] def rnProjs (r : Ren) :
    List ProjectionElem → Option (List ProjectionElem)
  | [] => some []
  | p :: ps =>
    match p with
    | .index l =>
      match r.name l with
      | none => none
      | some n =>
        match rnProjs r ps with
        | some qs => some (.index n :: qs)
        | none => none
    | .downcast v =>
      match noIndex ps with
      | true => some (.downcast v :: ps)
      | false => none
    | .deref | .field _ _ | .constantIndex _ _ _ | .subslice _ _ _
    | .unsupported =>
      match rnProjs r ps with
      | some qs => some (p :: qs)
      | none => none

/-- Rename the locals of a place. -/
@[expose] def rnPlace (r : Ren) (pl : Place) : Option Place :=
  match r.name pl.localId, rnProjs r pl.projection with
  | some n, some qs => some ⟨n, qs⟩
  | _, _ => none

theorem rnProjs_noIndex (r : Ren) :
    ∀ {ps : List ProjectionElem}, noIndex ps = true → rnProjs r ps = some ps
  | [], _ => rfl
  | p :: ps, h => by
    induction p with
    | index l => injection h
    | downcast v =>
      have h' : noIndex ps = true := h
      unfold rnProjs
      rw [h']
    | _ =>
      have ih := rnProjs_noIndex r (ps := ps) h
      unfold rnProjs
      rw [ih]

/-- The two ways in which a renamed projection starts. -/
theorem rnProjs_cons {r : Ren} {p : ProjectionElem}
    {ps qs : List ProjectionElem} (h : rnProjs r (p :: ps) = some qs) :
    ∃ qs', rnProjs r ps = some qs' ∧
      ((∀ l, p ≠ .index l) ∧ qs = p :: qs' ∨
        ∃ l n, p = .index l ∧ r.name l = some n ∧ qs = .index n :: qs') := by
  induction p with
  | index l =>
    unfold rnProjs at h
    dsimp only at h
    induction hn : r.name l with
    | none => rw [hn] at h; injection h
    | some n =>
      induction hq : rnProjs r ps with
      | none => rw [hn, hq] at h; injection h
      | some qs' =>
        rw [hn, hq] at h
        injection h with h
        exact ⟨qs', rfl, .inr ⟨l, n, rfl, hn, h.symm⟩⟩
  | downcast v =>
    unfold rnProjs at h
    induction hI : noIndex ps with
    | false => rw [hI] at h; injection h
    | true =>
      rw [hI] at h
      injection h with h
      exact ⟨ps, rnProjs_noIndex r hI,
        .inl ⟨fun l hc => (by injection hc), h.symm⟩⟩
  | _ =>
    unfold rnProjs at h
    induction hq : rnProjs r ps with
    | none => rw [hq] at h; injection h
    | some qs' =>
      rw [hq] at h
      injection h with h
      exact ⟨qs', rfl, .inl ⟨fun l hc => (by injection hc), h.symm⟩⟩

theorem rnProjs_downcast {r : Ren} {v : Nat} {ps qs : List ProjectionElem}
    (h : rnProjs r (.downcast v :: ps) = some qs) : qs = .downcast v :: ps := by
  unfold rnProjs at h
  induction hI : noIndex ps with
  | false => rw [hI] at h; injection h
  | true => rw [hI] at h; injection h with h; exact h.symm

/-- A projection that can be renamed is unchanged when all names stay. -/
theorem rnProjs_self {r : Ren} {T : LocalId → Option MirTy}
    {i j : LocalId → Bool} :
    ∀ {ps qs : List ProjectionElem}, rnProjs r ps = some qs →
      rnProjs (.self T i j) ps = some ps ∧ rnProjs (.self T i j) qs = some qs
  | [], qs, h => by
    injection h with h
    subst h
    exact ⟨rfl, rfl⟩
  | p :: ps, qs, h => by
    cases p with
    | downcast v =>
      have hq := rnProjs_downcast h
      subst hq
      unfold rnProjs at h
      unfold rnProjs
      cases hI : noIndex ps with
      | false => rw [hI] at h; injection h
      | true => exact ⟨rfl, rfl⟩
    | _ =>
      exact match rnProjs_cons h with
      | ⟨qs', hq', hc⟩ => by
        have ih := rnProjs_self (T := T) (i := i) (j := j) hq'
        exact match hc with
        | .inl ⟨hp, he⟩ => by
          subst he
          first
          | exact absurd rfl (hp _)
          | (unfold rnProjs; rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩)
        | .inr ⟨l, n, hp, hn, he⟩ => by
          subst he
          first
          | cases hp; unfold rnProjs; rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩
          | injection hp

theorem rnPlace_inv {r : Ren} {pl pl' : Place} (h : rnPlace r pl = some pl') :
    ∃ (n : LocalId) (qs : List ProjectionElem), pl' = ⟨n, qs⟩ ∧
      r.name pl.localId = some n ∧ rnProjs r pl.projection = some qs := by
  unfold rnPlace at h
  induction hn : r.name pl.localId with
  | none => rw [hn] at h; injection h
  | some n =>
    induction hq : rnProjs r pl.projection with
    | none => rw [hn, hq] at h; injection h
    | some qs =>
      rw [hn, hq] at h
      injection h with h
      exact ⟨n, qs, h.symm, rfl, rfl⟩

theorem rnPlace_self {r : Ren} {T : LocalId → Option MirTy}
    {i j : LocalId → Bool} {pl pl' : Place}
    (h : rnPlace r pl = some pl') :
    rnPlace (.self T i j) pl = some pl ∧ rnPlace (.self T i j) pl' = some pl' := by
  exact match rnPlace_inv h with
  | ⟨n, qs, he, _, hq⟩ => by
    subst he
    have hs := rnProjs_self (T := T) (i := i) (j := j) hq
    unfold rnPlace
    rw [hs.1, hs.2]
    exact ⟨rfl, rfl⟩

section
variable {r : Ren} {tys τ : List MirTy} {ls ρ : List LocalSlot}
  {m : MemoryState}

theorem readIndexLocal_rn (hS : Sees r tys ls τ ρ) {k n : LocalId} {i : Nat}
    (hn : r.name k = some n) (h : readIndexLocalV2 tys ls m k = .ok i) :
    readIndexLocalV2 τ ρ m n = .ok i := by
  unfold readIndexLocalV2 at h
  unfold readIndexLocalV2
  induction ht : Trusted.MirSemantics.getElem? tys k with
  | none => rw [ht] at h; injection h
  | some t =>
    induction hs : Trusted.MirSemantics.getElem? ls k with
    | none =>
      rw [ht, hs] at h
      cases t with
      | int w s => induction w <;> induction s <;> injection h
      | _ => injection h
    | some s =>
      rw [ht, hs] at h
      rw [hS.ty hn ht, hS.slot hn hs]
      exact h

theorem resolve_rn (hS : Sees r tys ls τ ρ) :
    ∀ {ps qs out : List ProjectionElem}, rnProjs r ps = some qs →
      resolveIndexProjsV2 tys ls m ps = .ok out →
      resolveIndexProjsV2 τ ρ m qs = .ok out
  | [], qs, out, hq, h => by
    injection hq with hq
    subst hq
    exact h
  | p :: ps, qs, out, hq, h => by
    exact match rnProjs_cons hq with
    | ⟨qs', hq', hc⟩ => by
      induction hr : resolveIndexProjsV2 tys ls m ps with
      | error k =>
        induction p with
        | index l =>
          unfold resolveIndexProjsV2 at h
          rw [hr] at h
          induction hi : readIndexLocalV2 tys ls m l with
          | error k => rw [hi] at h; injection h
          | ok i => rw [hi] at h; injection h
        | _ => unfold resolveIndexProjsV2 at h; rw [hr] at h; injection h
      | ok out' =>
        have ih := resolve_rn hS hq' hr
        exact match hc with
        | .inl ⟨hp, he⟩ => by
          subst he
          induction p with
          | index l => exact absurd rfl (hp l)
          | _ =>
            unfold resolveIndexProjsV2 at h
            unfold resolveIndexProjsV2
            rw [hr] at h
            rw [ih]
            exact h
        | .inr ⟨l, n, hp, hn, he⟩ => by
          subst hp
          subst he
          unfold resolveIndexProjsV2 at h
          unfold resolveIndexProjsV2
          induction hi : readIndexLocalV2 tys ls m l with
          | error k => rw [hi] at h; injection h
          | ok i =>
            rw [hi, hr] at h
            rw [readIndexLocal_rn hS hn hi, ih]
            exact h

/-- Reading `*p`. -/
theorem readPlace_deref {tys : List MirTy} {ls : List LocalSlot}
    {τ : List MirTy} {ρ : List LocalSlot} {k n : LocalId}
    {t : MirTy} {s : LocalSlot}
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? τ n = some t)
    (hs' : Trusted.MirSemantics.getElem? ρ n = some s) :
    readPlaceV2 τ ρ m false ⟨n, [.deref]⟩ =
      relist ρ m (readPlaceV2 tys ls m false ⟨k, [.deref]⟩) := by
  unfold readPlaceV2
  dsimp only
  refine Maps.slot ht hs ht' hs' (fun t s _ _ _ h => by
      induction s <;> first | rfl | exact absurd rfl h)
    (fun t s _ _ _ h => by induction s <;> first | rfl | exact absurd rfl h) rfl ?_
  cases t with
  | ref mu pt | rawPtr mu pt =>
    refine .skip rfl (.skip rfl (.ite rfl (.opt rfl fun lay => .ptr
      (fun v _ _ _ _ h => by cases v <;> first | rfl | injection h)
      (fun v _ _ _ _ h => by cases v <;> first | rfl | injection h)
      (fun _ => rfl) rfl
      (fun pv => .opt (.ite rfl (.exc (fun _ => rfl) fun _ => rfl))
        fun aid => .exc (fun _ => rfl) fun o => ?_) fun _ => rfl)))
    -- The value that was read may be a reference.
    cases pt with
    | ref _ _ =>
      induction o with
      | none => rfl
      | some v => exact .ite rfl rfl
    | _ => rfl
  | _ => rfl

/-- Reading a projection of `*p`. -/
theorem readPlace_via {k n : LocalId} {t : MirTy} {s : LocalSlot}
    {p : ProjectionElem} {ps qs out : List ProjectionElem}
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? τ n = some t)
    (hs' : Trusted.MirSemantics.getElem? ρ n = some s)
    (hne : qs.isEmpty = false)
    (hr : resolveIndexProjsV2 tys ls m (p :: ps) = .ok out)
    (hr' : resolveIndexProjsV2 τ ρ m qs = .ok out) :
    readPlaceV2 τ ρ m false ⟨n, .deref :: qs⟩ =
      relist ρ m (readPlaceV2 tys ls m false ⟨k, .deref :: p :: ps⟩) := by
  unfold readPlaceV2
  dsimp only
  rw [ht, hs, ht', hs', hne, hr', hr]
  cases t with
  | ref mu pt =>
    induction s with
    | dead => rfl
    | immediate o =>
      exact readDerefProjected_relist ls ρ m true pt (.immediate o) out
    | indirect mp =>
      exact readDerefProjected_relist ls ρ m true pt (.indirect mp) out
    | partialTuple fs =>
      exact readDerefProjected_relist ls ρ m true pt (.partialTuple fs) out
    | movedEnumDiscr v =>
      exact readDerefProjected_relist ls ρ m true pt (.movedEnumDiscr v) out
  | rawPtr mu pt =>
    induction s with
    | dead => rfl
    | immediate o =>
      exact readDerefProjected_relist ls ρ m false pt (.immediate o) out
    | indirect mp =>
      exact readDerefProjected_relist ls ρ m false pt (.indirect mp) out
    | partialTuple fs =>
      exact readDerefProjected_relist ls ρ m false pt (.partialTuple fs) out
    | movedEnumDiscr v =>
      exact readDerefProjected_relist ls ρ m false pt (.movedEnumDiscr v) out
  | _ => induction s <;> rfl

/-- Only an existing local can be read. -/
theorem read_local {mv : Bool} {k : LocalId} {ps : List ProjectionElem} :
    Gives (fun _ => ∃ t s, Trusted.MirSemantics.getElem? tys k = some t ∧
        Trusted.MirSemantics.getElem? ls k = some s)
      (readPlaceV2 tys ls m mv ⟨k, ps⟩) := by
  induction ht : Trusted.MirSemantics.getElem? tys k with
  | none => unfold readPlaceV2; dsimp only; rw [ht]; exact .error
  | some t =>
    induction hs : Trusted.MirSemantics.getElem? ls k with
    | none => unfold readPlaceV2; dsimp only; rw [ht, hs]; exact .error
    | some s => exact .const ⟨t, s, rfl, rfl⟩

/-- A projection that can be read has index locals that can be read. -/
theorem read_resolves {k : LocalId} {p : ProjectionElem}
    {ps : List ProjectionElem}
    {x : MirTy × Option Val × List LocalSlot × MemoryState}
    (h : readPlaceV2 tys ls m false ⟨k, p :: ps⟩ = .ok x) (hp : p ≠ .deref)
    (hD : ∀ v, p = .downcast v → optionTupleFieldV2 v ps = none) :
    ∃ out, resolveIndexProjsV2 tys ls m (p :: ps) = .ok out := by
  induction hr : resolveIndexProjsV2 tys ls m (p :: ps) with
  | ok out => exact ⟨out, rfl⟩
  | error e =>
    have hG : Gives (fun _ => False)
        (readPlaceV2 tys ls m false ⟨k, p :: ps⟩) := by
      unfold readPlaceV2
      dsimp only
      refine .slot (fun t s _ _ _ h => by
          induction s <;> first | rfl | exact absurd rfl h)
        (fun _ => .error) (fun _ => .error) (fun _ => .error) fun t s => ?_
      induction p with
      | deref => exact absurd rfl hp
      | unsupported => exact .error
      | downcast v => dsimp only; rw [hD v rfl, hr]; exact .error
      | _ => rw [hr]; exact .error
    exact (hG _ h).elim

/-- Reading a place without moving it. -/
theorem readPlace_rn (hS : Sees r tys ls τ ρ) {pl pl' : Place}
    {x : MirTy × Option Val × List LocalSlot × MemoryState}
    (hp : rnPlace r pl = some pl') (h : readPlaceV2 tys ls m false pl = .ok x) :
    readPlaceV2 τ ρ m false pl' =
      relist ρ m (readPlaceV2 tys ls m false pl) := by
  exact match pl, rnPlace_inv hp with
  | ⟨k, ps⟩, ⟨n, qs, hpl, hn, hq⟩ => by
    subst hpl
    dsimp only at hn hq
    exact match read_local _ h with
    | ⟨t, s, ht, hs⟩ => by
      have ht' := hS.ty hn ht
      have hs' := hS.slot hn hs
      induction ps with
      | nil =>
        injection hq with hq
        subst hq
        unfold readPlaceV2
        dsimp only
        refine Maps.slot ht hs ht' hs'
          (fun _ s _ _ _ h => by
            induction s <;> first | rfl | exact absurd rfl h)
          (fun _ s _ _ _ h => by
            induction s <;> first | rfl | exact absurd rfl h) rfl ?_
        induction s with
        | indirect mp => exact .ite rfl (.exc (fun _ => rfl) fun _ => rfl)
        | _ => exact .ite rfl rfl
      | cons p ps =>
        exact match rnProjs_cons hq with
        | ⟨qs', hq', hc⟩ => by
          induction p with
          | deref =>
            exact match hc with
            | .inr ⟨_, _, hp, _, _⟩ => nomatch hp
            | .inl ⟨_, he⟩ => by
              subst he
              induction ps with
              | nil =>
                injection hq' with hq'
                subst hq'
                exact readPlace_deref ht hs ht' hs'
              | cons p' ps' =>
                have hne : qs'.isEmpty = false := by
                  exact match rnProjs_cons hq' with
                  | ⟨_, _, .inl ⟨_, he⟩⟩ => by subst he; rfl
                  | ⟨_, _, .inr ⟨_, _, _, _, he⟩⟩ => by subst he; rfl
                induction hr : resolveIndexProjsV2 tys ls m (p' :: ps') with
                | error e =>
                  unfold readPlaceV2 at h
                  dsimp only at h
                  rw [ht, hs, hr] at h
                  induction s <;> injection h
                | ok out =>
                  exact readPlace_via ht hs ht' hs' hne hr
                    (resolve_rn hS hq' hr)
          | unsupported =>
            unfold readPlaceV2 at h
            dsimp only at h
            rw [ht, hs] at h
            induction s <;> injection h
          | downcast v =>
            have hd := rnProjs_downcast hq
            subst hd
            induction hi : optionTupleFieldV2 v ps with
            | some info =>
              unfold readPlaceV2
              dsimp only
              rw [ht, hs, ht', hs', hi]
              induction s with
              | dead => rfl
              | _ => exact readOptionTupleField_relist ls ρ m k n t _ info
            | none =>
              exact match read_resolves h (fun h => nomatch h) (fun w hw => by
                injection hw with hw; subst hw; exact hi) with
              | ⟨out, hr⟩ => by
                unfold readPlaceV2
                dsimp only
                refine Maps.slot ht hs ht' hs'
                  (fun _ s _ _ _ h => by
                    induction s <;> first | rfl | exact absurd rfl h)
                  (fun _ s _ _ _ h => by
                    induction s <;> first | rfl | exact absurd rfl h) rfl (.at2 hi hi
                  (.skip rfl (.at2 hr (resolve_rn hS hq hr) ?_)))
                induction s with
                | immediate o =>
                  induction o with
                  | none => rfl
                  | some v =>
                    exact .exc2 (fun _ => .skip rfl
                      (.exc2 (fun _ => rfl) fun _ _ => rfl)) fun _ _ => rfl
                | indirect mp =>
                  refine .exc2 (fun _ => rfl) fun _ _ => ?_
                  dsimp only
                  exact .exc (fun _ => rfl) fun _ => rfl
                | _ => rfl
          | field idx fTy =>
            exact match read_resolves h (fun h => nomatch h)
              (fun _ h => nomatch h) with
            | ⟨out, hr⟩ => by
              have he : qs = .field idx fTy :: qs' := by
                exact match hc with
                | .inr ⟨_, _, hp, _, _⟩ => nomatch hp
                | .inl ⟨_, he⟩ => he
              subst he
              unfold readPlaceV2
              dsimp only
              have hr' := resolve_rn hS hq hr
              refine Maps.slot ht hs ht' hs'
                (fun _ s _ _ _ h => by
                  induction s <;> first | rfl | exact absurd rfl h)
                (fun _ s _ _ _ h => by
                  induction s <;> first | rfl | exact absurd rfl h) rfl (.skip rfl
                (.at2 hr hr' ?_))
              induction s with
              | immediate o =>
                induction o with
                | none => rfl
                | some v =>
                  refine .exc2 (fun _ => ?_) fun _ _ => rfl
                  dsimp only
                  exact .exc2 (fun _ => rfl) fun _ _ => rfl
              | indirect mp =>
                refine .exc2 (fun _ => rfl) fun _ _ => ?_
                dsimp only
                exact .exc (fun _ => rfl) fun _ => rfl
              | partialTuple fs =>
                induction ps with
                | nil =>
                  injection hq' with hq'
                  subst hq'
                  cases t with
                  | tuple ts =>
                    dsimp only
                    induction Trusted.MirSemantics.getElem? ts idx with
                    | none => rfl
                    | some e =>
                      induction Trusted.MirSemantics.getElem? fs idx with
                      | none => rfl
                      | some o =>
                        induction o with
                        | none => rfl
                        | some v => exact .skip rfl (.ite rfl rfl)
                  | _ => rfl
                | cons p' ps' =>
                  exact match rnProjs_cons hq' with
                  | ⟨_, _, .inl ⟨_, he⟩⟩ => by subst he; rfl
                  | ⟨_, _, .inr ⟨_, _, _, _, he⟩⟩ => by subst he; rfl
              | _ => rfl
          | index l =>
            exact match read_resolves h (fun h => nomatch h)
              (fun _ h => nomatch h) with
            | ⟨out, hr⟩ => by
              have hr' := resolve_rn hS hq hr
              exact match hc with
              | .inl ⟨hp, _⟩ => absurd rfl (hp _)
              | .inr ⟨_, _, _, _, he⟩ => by
                subst he
                unfold readPlaceV2
                dsimp only
                refine Maps.slot ht hs ht' hs'
                  (fun _ s _ _ _ h => by
                    induction s <;> first | rfl | exact absurd rfl h)
                  (fun _ s _ _ _ h => by
                    induction s <;> first | rfl | exact absurd rfl h) rfl
                  (.skip rfl (.at2 hr hr' ?_))
                induction s with
                | immediate o =>
                  induction o with
                  | none => rfl
                  | some v =>
                    exact .exc2 (fun _ => .skip rfl
                      (.exc2 (fun _ => rfl) fun _ _ => rfl)) fun _ _ => rfl
                | indirect mp =>
                  refine .exc2 (fun _ => rfl) fun _ _ => ?_
                  dsimp only
                  exact .exc (fun _ => rfl) fun _ => rfl
                | _ => rfl
          | constantIndex _ _ _ | subslice _ _ _ =>
            exact match read_resolves h (fun h => nomatch h)
              (fun _ h => nomatch h) with
            | ⟨out, hr⟩ => by
              have hr' := resolve_rn hS hq hr
              exact match hc with
              | .inr ⟨_, _, hp, _, _⟩ => nomatch hp
              | .inl ⟨_, he⟩ => by
                subst he
                unfold readPlaceV2
                dsimp only
                refine Maps.slot ht hs ht' hs'
                  (fun _ s _ _ _ h => by
                    induction s <;> first | rfl | exact absurd rfl h)
                  (fun _ s _ _ _ h => by
                    induction s <;> first | rfl | exact absurd rfl h) rfl
                  (.skip rfl (.at2 hr hr' ?_))
                induction s with
                | immediate o =>
                  induction o with
                  | none => rfl
                  | some v =>
                    exact .exc2 (fun _ => .skip rfl
                      (.exc2 (fun _ => rfl) fun _ _ => rfl)) fun _ _ => rfl
                | indirect mp =>
                  refine .exc2 (fun _ => rfl) fun _ _ => ?_
                  dsimp only
                  exact .exc (fun _ => rfl) fun _ => rfl
                | _ => rfl

end

end Anneal.EquivV2
