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
public import Anneal.EquivV2.After
public import Anneal.EquivV2.Effect
public import Anneal.EquivV2.Prepare
public import Anneal.EquivV2.Ops

public section

/-!
# The same effect on both sides (`Anneal.EquivV2.Together`)

`together` prepares an effect on both sides. If the effects are equal, both
sides reach the same memory, and one table describes the locals of both.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The table and the locals of both sides after the same effect. -/
@[expose] noncomputable def together (P₁ : Option Prep)
    (P₂ : List Entry → Option Prep) :
    Option (List Entry × List Loc × List Loc) :=
  match P₁ with
  | none => none
  | some P₁ =>
    match P₂ P₁.es with
    | none => none
    | some P₂ =>
      match effEq P₁.eff P₂.eff with
      | false => none
      | true =>
        match P₁.post P₂.es.length (afterEff P₂.es P₂.eff) with
        | none => none
        | some (es₄, σ₁) =>
          match P₂.post P₂.es.length es₄ with
          | none => none
          | some (es₅, σ₂) => some (es₅, σ₁, σ₂)

theorem together_inv {P₁ : Option Prep} {P₂ : List Entry → Option Prep}
    {es' : List Entry} {σ₁ σ₂ : List Loc}
    (h : together P₁ P₂ = some (es', σ₁, σ₂)) :
    ∃ Q₁ Q₂ es₄, P₁ = some Q₁ ∧ P₂ Q₁.es = some Q₂ ∧ Q₁.eff = Q₂.eff ∧
      Q₁.post Q₂.es.length (afterEff Q₂.es Q₂.eff) = some (es₄, σ₁) ∧
      Q₂.post Q₂.es.length es₄ = some (es', σ₂) := by
  unfold together at h
  cases P₁ with
  | none => injection h
  | some Q₁ =>
    dsimp only at h
    cases h2 : P₂ Q₁.es with
    | none => rw [h2] at h; injection h
    | some Q₂ =>
      rw [h2] at h
      dsimp only at h
      cases h3 : effEq Q₁.eff Q₂.eff with
      | false => rw [h3] at h; injection h
      | true =>
        rw [h3] at h
        dsimp only at h
        cases h4 : Q₁.post Q₂.es.length (afterEff Q₂.es Q₂.eff) with
        | none => rw [h4] at h; injection h
        | some q =>
          exact match q, h4 with
          | (es₄, σ₁'), h4 => by
            rw [h4] at h
            dsimp only at h
            cases h5 : Q₂.post Q₂.es.length es₄ with
            | none => rw [h5] at h; injection h
            | some q =>
              exact match q, h5 with
              | (es₅, σ₂'), h5 => by
                rw [h5] at h
                injection h with h
                injection h with h6 h
                injection h with h7 h8
                subst h6
                subst h7
                subst h8
                exact ⟨Q₁, Q₂, es₄, rfl, h2, effEq_sound h3, h4, h5⟩

theorem grows_slot {ρ ρ' : List LocalSlot} (h : Grows ρ ρ') {i : Nat}
    {s : Option LocalSlot} {t : MirTy} {b : Bool}
    (hs : Trusted.MirSemantics.getElem? ρ i = s) (hF : Fits (some (t, b)) s) :
    Trusted.MirSemantics.getElem? ρ' i = s := by
  cases s with
  | none => cases b <;> exact absurd hF id
  | some sl => exact h hs

/-- Both sides after an effect that they have in common. `R` says how the second
side continues. -/
theorem merge_ok {vt : List VTableDesc} {m m₁ : MemoryState}
    {es es₄ es' : List Entry} {ρ : List LocalSlot} {tys₁ tys₂ : List MirTy}
    {ls₁ : List LocalSlot} {P₁ P₂ : Prep} {σ₁ σ₂ : List Loc}
    {R : MemoryState → List LocalSlot → Prop}
    (h₁ : P₁.Ok vt tys₁ m es ρ m₁ ls₁)
    (h₂ : ∀ {ρ₁ : List LocalSlot}, TableOk vt m P₁.es ρ₁ →
      Grows (tysOf es) (tysOf P₁.es) → Grows ρ ρ₁ →
      (∀ (τ' : List MirTy) (ρ' : List LocalSlot), Grows (tysOf P₁.es) τ' →
        Grows ρ₁ ρ' → P₁.eff.run vt m τ' ρ' ≠ none) →
        ∃ m₂ ls₂, R m₂ ls₂ ∧ P₂.Ok vt tys₂ m P₁.es ρ₁ m₂ ls₂)
    (hE : P₁.eff = P₂.eff)
    (hp₁ : P₁.post P₂.es.length (afterEff P₂.es P₂.eff) = some (es₄, σ₁))
    (hp₂ : P₂.post P₂.es.length es₄ = some (es', σ₂)) :
    ∃ ls₂ ρ', R m₁ ls₂ ∧ TableOk vt m₁ es' ρ' ∧
      Tracks tys₁ ls₁ σ₁ (tysOf es') ρ' ∧
      Tracks tys₂ ls₂ σ₂ (tysOf es') ρ' ∧
      Grows (tysOf es) (tysOf es') ∧ Grows ρ ρ' := by
  exact match h₁ with
  | ⟨ρ₁, s₁, hT₁, hτ₁, hρ₁, hR₁, hP₁⟩ => by
    exact match h₂ hT₁ hτ₁ hρ₁ (fun τ' ρ' h h' hc => by
        rw [hR₁ τ' ρ' h h'] at hc; injection hc) with
    | ⟨m₂, ls₂, hRest, ρ₂, s₂, hT₂, hτ₂, hρ₂, hR₂, hP₂⟩ => by
      have hA := hR₁ _ _ hτ₂ hρ₂
      have hB := hR₂ _ _ (Grows.refl _) (Grows.refl _)
      rw [hE, hB] at hA
      injection hA with hA
      injection hA with hm hs
      subst hm
      subst hs
      have hF := run_fits hB
      have hAft := afterEff_ok hT₂ hB
      exact match hP₁ hAft.1 (Grows.trans hτ₂ hAft.2.1)
          (Grows.trans hρ₂ hAft.2.2.1) (fun hm => hAft.2.2.2 (hE ▸ hm)) hp₁ with
      | ⟨ρ₄, hN₁⟩ => by
        exact match hP₂ hN₁.ok (Grows.trans hAft.2.1 hN₁.tys)
            (Grows.trans hAft.2.2.1 hN₁.slots) (fun hm => by
              have hNew := hAft.2.2.2 hm
              rw [hm] at hF
              exact ⟨hN₁.tys hNew.1, grows_slot hN₁.slots hNew.2 hF⟩) hp₂ with
        | ⟨ρ₅, hN₂⟩ => ⟨ls₂, ρ₅, hRest, hN₂.ok,
            hN₁.tracks.grow hN₂.tys hN₂.slots, hN₂.tracks,
            hτ₁.trans (Grows.trans hτ₂ (Grows.trans hAft.2.1
              (Grows.trans hN₁.tys hN₂.tys))),
            hρ₁.trans (Grows.trans hρ₂ (Grows.trans hAft.2.2.1
              (Grows.trans hN₁.slots hN₂.slots)))⟩

end Anneal.EquivV2
