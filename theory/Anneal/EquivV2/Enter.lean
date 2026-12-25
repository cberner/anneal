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
public import Anneal.AutoV2.Entry
public import Anneal.AutoV2.Lists
public import Anneal.EquivV2.Beq
public import Anneal.EquivV2.Silent

public section

/-!
# Entering two frames (`Anneal.EquivV2.Enter`)

Two bodies with the same parameters start with the same arguments. This holds
for the entry point of an execution and for every call.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- What the locals of a body hold on entry, if `arg` describes the
arguments. -/
@[expose] noncomputable def entryLocs (body : Body) (arg : Nat → Loc) :
    List MirTy → Nat → List Entry → Option (List Entry × List Loc)
  | [], _, es => some (es, [])
  | ty :: tys, k, es =>
    let slot : Option (List Entry × Loc) :=
      match Nat.beq k 0 with
      | true => startLoc es ty
      | false =>
        match Nat.ble k body.argumentCount with
        | true => some (es, arg (k - 1))
        | false =>
          match hasStorageAnnotation body k with
          | true => some (es, .dead)
          | false => startLoc es ty
    match slot with
    | none => none
    | some (es', l) =>
      match entryLocs body arg tys (k + 1) es' with
      | some (es'', σ) => some (es'', l :: σ)
      | none => none

/-- What is known about an argument of type `t`. The arguments of an execution,
for which `top` holds, refer to memory that existed before it. -/
@[expose] def argFact (top : Bool) (t : MirTy) : Fact :=
  match top, t with
  | true, .ref _ _ => .outside
  | _, _ => .none

/-- The entries of the arguments. -/
@[expose] def argEntries (top : Bool) (tys : List MirTy) : List Entry :=
  tys.map (fun t => ⟨t, false, none, argFact top t, none⟩)

/-- What is known when two bodies are called with the same arguments, which have
the entries from 0 on. -/
@[expose] noncomputable def entrySync (top : Bool) (a b : Body) :
    Option (List Entry × List Loc × List Loc) :=
  match Nat.beq a.argumentCount b.argumentCount &&
      listEq MirTy.beq (a.locals.take (a.argumentCount + 1))
        (b.locals.take (b.argumentCount + 1)) with
  | false => none
  | true =>
    match entryLocs a .at a.locals 0 (argEntries top (AutoV2.paramTys a)) with
    | none => none
    | some (es, σ₁) =>
      match entryLocs b .at b.locals 0 es with
      | some (es', σ₂) => some (es', σ₁, σ₂)
      | none => none

/-- The type of a parameter. -/
theorem param_ty {body : Body} {i : Nat} {t : MirTy}
    (h : Trusted.MirSemantics.getElem? body.locals (i + 1) = some t)
    (hi : i + 1 ≤ body.argumentCount) :
    Trusted.MirSemantics.getElem? (AutoV2.paramTys body) i = some t := by
  unfold AutoV2.paramTys
  rw [AutoV2.getElem?_take _ _ _ hi]
  cases hl : body.locals with
  | nil => rw [hl] at h; injection h
  | cons x xs => rw [hl] at h; exact h

theorem sameParams {a b : Body}
    (hl : a.locals.take (a.argumentCount + 1) =
      b.locals.take (b.argumentCount + 1)) :
    AutoV2.paramTys a = AutoV2.paramTys b := by
  have hT : ∀ (xs : List MirTy) (n : Nat),
      (xs.drop 1).take n = (xs.take (n + 1)).drop 1 := by
    intro xs n
    cases xs with
    | nil => cases n <;> rfl
    | cons x xs => rfl
  unfold AutoV2.paramTys
  rw [hT, hT, hl]

section
variable {vt : List VTableDesc} {m : MemoryState}

/-- Argument `i` is the entry `arg i` of the table. -/
structure Params (tys : List MirTy) (vals : List Val) (arg : Nat → Loc)
    (es : List Entry) (ρ : List LocalSlot) : Prop where
  loc : ∀ {i : Nat} {t : MirTy},
    Trusted.MirSemantics.getElem? tys i = some t →
      ∃ n v, arg i = .at n ∧
        Trusted.MirSemantics.getElem? (tysOf es) n = some t ∧
        Trusted.MirSemantics.getElem? vals i = some v ∧
        Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v))

theorem Params.grow {tys : List MirTy} {vals : List Val} {arg : Nat → Loc}
    {es es' : List Entry} {ρ ρ' : List LocalSlot} (h : Params tys vals arg es ρ)
    (hT : Grows (tysOf es) (tysOf es')) (hR : Grows ρ ρ') :
    Params tys vals arg es' ρ' :=
  ⟨fun hi => match h.loc hi with
    | ⟨n, v, h1, h2, h3, h4⟩ => ⟨n, v, h1, hT h2, h3, hR h4⟩⟩

theorem check_get : ∀ {tys : List MirTy} {vals : List Val},
    checkArgsMatchV2 vals tys = true → vals.length = tys.length ∧
      ∀ {i : Nat} {t : MirTy}, Trusted.MirSemantics.getElem? tys i = some t →
        ∃ v, Trusted.MirSemantics.getElem? vals i = some v ∧
          checkValV2 v t = true
  | [], [], _ => ⟨rfl, fun h => (by injection h)⟩
  | [], _ :: _, h => by injection h
  | _ :: _, [], h => by injection h
  | t :: tys, v :: vals, h => by
    have ih := check_get (tys := tys) (bool_and_right h)
    refine ⟨congrArg Nat.succ ih.1, fun {i t'} hi => ?_⟩
    cases i with
    | zero =>
      injection hi with hi
      subst hi
      exact ⟨v, rfl, bool_and_left h⟩
    | succ i => exact ih.2 (i := i) hi

theorem tysOf_args {top : Bool} :
    ∀ tys : List MirTy, tysOf (argEntries top tys) = tys
  | [] => rfl
  | t :: tys => congrArg (List.cons t) (tysOf_args tys)

/-- The references among the arguments point into allocated memory. -/
@[expose] def KnownArgs (m : MemoryState) (tys : List MirTy)
    (vals : List Val) : Prop :=
  ∀ {i : Nat} {mu : Mutability} {pt : MirTy} {v : Val} {a : AllocId},
    Trusted.MirSemantics.getElem? tys i = some (.ref mu pt) →
      Trusted.MirSemantics.getElem? vals i = some v → homeOf v = some a →
        a < m.nextAllocId

/-- The table of the arguments. -/
theorem argEntries_ok {top : Bool} {tys : List MirTy} {vals : List Val}
    (h : checkArgsMatchV2 vals tys = true)
    (hK : top = true → KnownArgs m tys vals) :
    TableOk vt m (argEntries top tys)
        (vals.map (fun v => .immediate (some v))) ∧
      Params tys vals .at (argEntries top tys)
        (vals.map (fun v => .immediate (some v))) := by
  have hG := check_get h
  have hSlot : ∀ {i : Nat} {t : MirTy},
      Trusted.MirSemantics.getElem? tys i = some t →
        ∃ v, Trusted.MirSemantics.getElem? vals i = some v ∧
          checkValV2 v t = true ∧
          Trusted.MirSemantics.getElem?
            (vals.map (fun v => LocalSlot.immediate (some v))) i =
              some (.immediate (some v)) := by
    intro i t hi
    exact match hG.2 hi with
    | ⟨v, h1, h2⟩ => ⟨v, h1, h2, by rw [AutoV2.getElem?_map, h1]; rfl⟩
  have hEntry : ∀ {n : Nat} {e : Entry}, Trusted.MirSemantics.getElem?
      (argEntries top tys) n = some e → ∃ t,
        Trusted.MirSemantics.getElem? tys n = some t ∧
          e = ⟨t, false, none, argFact top t, none⟩ := by
    intro n e hn
    unfold argEntries at hn
    rw [AutoV2.getElem?_map] at hn
    cases ht : Trusted.MirSemantics.getElem? tys n with
    | none => rw [ht] at hn; injection hn
    | some t => rw [ht] at hn; injection hn with hn; exact ⟨t, rfl, hn.symm⟩
  refine ⟨⟨?_, fun {n e} hn => ?_, fun {n e v} hn hO hv => ?_⟩,
    ⟨fun {i t} hi => ?_⟩⟩
  · unfold argEntries
    rw [length_map, length_map, hG.1]
  · exact match hEntry hn with
    | ⟨t, ht, he⟩ => by
      subst he
      exact match hSlot ht with
      | ⟨v, _, h2, h3⟩ => by
        refine ⟨_, h3, v, rfl, h2, ?_, fun hk => (by injection hk),
          fun hk => by injection hk⟩
        change (argFact top t).Holds v
        cases top <;> cases t <;> exact trivial
  · exact match hEntry hn with
    | ⟨t, ht, he⟩ => by
      subst he
      exact match hSlot ht with
      | ⟨w, h1, _, h3⟩ => by
        rw [h3] at hv
        injection hv with hv
        injection hv with hv
        injection hv with hv
        subst hv
        have hO : argFact top t = .outside := hO
        cases top with
        | false => injection hO
        | true =>
          cases t with
          | ref mu pt =>
            refine fun ha => ⟨hK rfl ht h1 ha, fun {k p} hk => ?_⟩
            rw [AutoV2.getElem?_map] at hk
            cases hw : Trusted.MirSemantics.getElem? vals k with
            | none => rw [hw] at hk; injection hk
            | some x => rw [hw] at hk; injection hk with hk; injection hk
          | _ => injection hO
  · exact match hSlot hi with
    | ⟨v, h1, _, h3⟩ => ⟨i, v, rfl, by rw [tysOf_args]; exact hi, h1, h3⟩

/-- `entryLocs` describes the locals of a body on entry. -/
theorem entryLocs_ok {body : Body} {arg : Nat → Loc} {vals : List Val} :
    ∀ {tys : List MirTy} {k : Nat} {es es' : List Entry} {ρ : List LocalSlot}
      {σ : List Loc},
    (∀ j, Trusted.MirSemantics.getElem? tys j =
      Trusted.MirSemantics.getElem? body.locals (k + j)) →
    entryLocs body arg tys k es = some (es', σ) → TableOk vt m es ρ →
    Params (AutoV2.paramTys body) vals arg es ρ →
    ∃ ρ', Next vt m tys es ρ es' σ (initLocalsLoop body vals k tys) ρ'
  | [], k, es, es', ρ, σ, _, h, hT, _ => by
    injection h with h
    injection h with h1 h2
    subst h1
    subst h2
    exact ⟨ρ, hT, ⟨rfl, fun hk => by injection hk⟩, Grows.refl _, Grows.refl _⟩
  | ty :: tys, k, es, es', ρ, σ, hTys, h, hT, hP => by
    have hTail : ∀ {es₁ : List Entry} {ρ₁ : List LocalSlot} {l : Loc},
        TableOk vt m es₁ ρ₁ → Grows (tysOf es) (tysOf es₁) → Grows ρ ρ₁ →
        l.Ok (ty :: tys) (initLocalsLoop body vals k (ty :: tys)) (tysOf es₁)
          ρ₁ 0 →
        (match entryLocs body arg tys (k + 1) es₁ with
          | some (es'', σ) => some (es'', l :: σ)
          | none => none) = some (es', σ) →
        ∃ ρ', Next vt m (ty :: tys) es ρ es' σ
          (initLocalsLoop body vals k (ty :: tys)) ρ' := by
      intro es₁ ρ₁ l hT₁ hτ hρ hl h
      cases hr : entryLocs body arg tys (k + 1) es₁ with
      | none => rw [hr] at h; injection h
      | some q =>
        exact match q, hr with
        | (es₂, σ₂), hr => by
          rw [hr] at h
          injection h with h
          injection h with h1 h2
          subst h1
          subst h2
          have hTys' : ∀ j, Trusted.MirSemantics.getElem? tys j =
              Trusted.MirSemantics.getElem? body.locals (k + 1 + j) := by
            intro j
            rw [Nat.add_right_comm k 1 j]
            exact hTys (j + 1)
          exact match entryLocs_ok hTys' hr hT₁ (hP.grow hτ hρ) with
          | ⟨ρ₂, hN⟩ => by
            refine ⟨ρ₂, hN.ok, ⟨congrArg Nat.succ hN.tracks.len,
              fun {j l'} hj => ?_⟩, Grows.trans hτ hN.tys,
              Grows.trans hρ hN.slots⟩
            cases j with
            | zero =>
              injection hj with hj
              subst hj
              exact hl.grow hN.tys hN.slots
            | succ j =>
              have hL := hN.tracks.loc (k := j) hj
              cases l' <;> exact hL
    have hStart : ∀ {es₁ : List Entry} {l : Loc},
        startLoc es ty = some (es₁, l) →
        (initLocalsLoop body vals k (ty :: tys)) = liveUninitSlot ty ::
          initLocalsLoop body vals (k + 1) tys →
        (match entryLocs body arg tys (k + 1) es₁ with
          | some (es'', σ) => some (es'', l :: σ)
          | none => none) = some (es', σ) →
        ∃ ρ', Next vt m (ty :: tys) es ρ es' σ
          (initLocalsLoop body vals k (ty :: tys)) ρ' := by
      intro es₁ l hs hE h
      exact match startLoc_ok (tys := ty :: tys) hT hs with
      | ⟨ρ₁, h1, h2, h3, h4⟩ =>
        hTail h1 h2 h3 (h4 rfl (by rw [hE]; rfl)) h
    unfold entryLocs at h
    dsimp only at h
    cases hk : Nat.beq k 0 with
    | true =>
      rw [hk] at h
      dsimp only at h
      cases hs : startLoc es ty with
      | none => rw [hs] at h; injection h
      | some q =>
        exact match q, hs with
        | (es₁, l), hs => by
          rw [hs] at h
          refine hStart hs ?_ h
          change (if Nat.beq k 0 then _ else _) :: _ = _
          rw [hk]
          rfl
    | false =>
      rw [hk] at h
      dsimp only at h
      cases hle : Nat.ble k body.argumentCount with
      | true =>
        rw [hle] at h
        dsimp only at h
        have hK : ∃ i, k = i + 1 := by
          cases k with
          | zero => injection hk
          | succ i => exact ⟨i, rfl⟩
        exact match hK with
        | ⟨i, hi⟩ => by
          subst hi
          have hTy := param_ty (body := body) (i := i) (t := ty)
            ((hTys 0).symm) (Nat.le_of_ble_eq_true hle)
          exact match hP.loc hTy with
          | ⟨n, v, h0, h3, h1, h2⟩ => by
            refine hTail (l := arg i) hT (Grows.refl _) (Grows.refl _) ?_ h
            rw [h0]
            refine ⟨ty, .immediate (some v), rfl, h3, ?_, h2⟩
            change some (if Nat.beq (i + 1) 0 then _ else
              if Nat.ble (i + 1) body.argumentCount then
                (match Trusted.MirSemantics.getElem? vals i with
                  | some v => LocalSlot.immediate (some v)
                  | none => .dead) else _) = _
            rw [hk, hle, h1]
            rfl
      | false =>
        rw [hle] at h
        dsimp only at h
        cases hA : hasStorageAnnotation body k with
        | true =>
          rw [hA] at h
          dsimp only at h
          refine hTail hT (Grows.refl _) (Grows.refl _) ?_ h
          change some (if Nat.beq k 0 then _ else
            if Nat.ble k body.argumentCount then _ else
              if hasStorageAnnotation body k then LocalSlot.dead else _) = _
          rw [hk, hle, hA]
          rfl
        | false =>
          rw [hA] at h
          dsimp only at h
          cases hs : startLoc es ty with
          | none => rw [hs] at h; injection h
          | some q =>
            exact match q, hs with
            | (es₁, l), hs => by
              rw [hs] at h
              refine hStart hs ?_ h
              change (if Nat.beq k 0 then _ else
                if Nat.ble k body.argumentCount then _ else
                  if hasStorageAnnotation body k then LocalSlot.dead
                  else liveUninitSlot ty) :: _ = _
              rw [hk, hle, hA]
              rfl

/-- Both bodies start with the same arguments. -/
theorem entrySync_ok {top : Bool} {a b : Body} {es : List Entry}
    {σ₁ σ₂ : List Loc} (h : entrySync top a b = some (es, σ₁, σ₂))
    {vals : List Val}
    (hv : checkArgsMatchV2 vals (AutoV2.paramTys a) = true)
    (hK : top = true → KnownArgs m (AutoV2.paramTys a) vals) :
    ∃ ρ, TableOk vt m es ρ ∧
      Tracks a.locals (initLocalsLoop a vals 0 a.locals) σ₁ (tysOf es) ρ ∧
      Tracks b.locals (initLocalsLoop b vals 0 b.locals) σ₂ (tysOf es) ρ := by
  unfold entrySync at h
  cases hI : Nat.beq a.argumentCount b.argumentCount &&
      listEq MirTy.beq (a.locals.take (a.argumentCount + 1))
        (b.locals.take (b.argumentCount + 1)) with
  | false => rw [hI] at h; injection h
  | true =>
    rw [hI] at h
    dsimp only at h
    have hPar := sameParams
      (listEq_sound (fun h => AutoV2.mirTy_beq_sound _ _ h)
        (bool_and_right hI))
    have hArg := argEntries_ok (vt := vt) (m := m) (top := top) hv hK
    cases h1 : entryLocs a .at a.locals 0
        (argEntries top (AutoV2.paramTys a)) with
    | none => rw [h1] at h; injection h
    | some q =>
      exact match q, h1 with
      | (es₁, τ₁), h1 => by
        rw [h1] at h
        dsimp only at h
        exact match entryLocs_ok (fun j => by rw [Nat.zero_add]) h1 hArg.1
            hArg.2 with
        | ⟨ρ₁, hN₁⟩ => by
          have hP₂ := hArg.2.grow hN₁.tys hN₁.slots
          rw [hPar] at hP₂
          cases h2 : entryLocs b .at b.locals 0 es₁ with
          | none => rw [h2] at h; injection h
          | some q =>
            exact match q, h2 with
            | (es₂, τ₂), h2 => by
              rw [h2] at h
              injection h with h
              injection h with h3 h
              injection h with h4 h5
              subst h3
              subst h4
              subst h5
              exact match entryLocs_ok (fun j => by rw [Nat.zero_add]) h2
                  hN₁.ok hP₂ with
              | ⟨ρ₂, hN₂⟩ => ⟨ρ₂, hN₂.ok,
                  hN₁.tracks.grow hN₂.tys hN₂.slots, hN₂.tracks⟩

end

end Anneal.EquivV2
