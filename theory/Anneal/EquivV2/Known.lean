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
public import Anneal.EquivV2.Negated

public section

/-!
# Locals with a known boolean (`Anneal.EquivV2.Known`)

`a && b` returns the constant `false` on one path and `b` on another one, and
`b && a` does so on other paths. Both sides return the same entry once every
local whose value is known to be a boolean has the first entry with that value.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Whether an entry is known to be the boolean `b`. -/
@[expose] noncomputable def hasBool (b : Bool) (e : Entry) : Bool :=
  match e.mem with
  | true => false
  | false =>
    match e.fact with
    | .bool b' => MirTy.beq e.ty .bool && boolEq b b'
    | .none | .is _ | .isNot _ | .outside => false

/-- The first entry that is known to be the boolean `b`. -/
@[expose] noncomputable def firstBool (b : Bool) (es : List Entry) (n : Nat) :
    Option Nat :=
  firstEntry (hasBool b) es n

/-- Another entry with the same value, if this is a known boolean. -/
@[expose] noncomputable def knownLoc (es : List Entry) (l : Loc) : Loc :=
  match l with
  | .at n =>
    match nth es n with
    | some e =>
      match e.mem, e.ty with
      | false, .bool =>
        match factAt es n with
        | .bool b =>
          match firstBool b es 0 with
          | some k => .at k
          | none => l
        | _ => l
      | _, _ => l
    | none => l
  | _ => l

theorem firstBool_ok {b : Bool} {es : List Entry} {n r : Nat}
    (h : firstBool b es n = some r) : ∃ i e, r = n + i ∧
      Trusted.MirSemantics.getElem? es i = some e ∧ e.mem = false ∧
        e.ty = .bool ∧ e.fact = .bool b := by
  exact match firstEntry_ok h with
  | ⟨i, e, h1, h2, h3⟩ => by
    unfold hasBool at h3
    cases hM : e.mem with
    | true => rw [hM] at h3; injection h3
    | false =>
      cases hF : e.fact with
      | bool b' =>
        rw [hM, hF] at h3
        have hB := boolEq_sound (bool_and_right h3)
        subst hB
        exact ⟨i, e, h1, h2, hM,
          AutoV2.mirTy_beq_sound _ _ (bool_and_left h3), hF⟩
      | _ => rw [hM, hF] at h3; injection h3

section
variable {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
  {ρ : List LocalSlot} {tys : List MirTy} {ls : List LocalSlot}

theorem knownLoc_ok (hT : TableOk vt m es ρ) {k : LocalId} {l : Loc}
    (h : l.Ok tys ls (tysOf es) ρ k) :
    (knownLoc es l).Ok tys ls (tysOf es) ρ k := by
  cases l with
  | «at» n =>
    unfold knownLoc
    dsimp only
    cases he : Trusted.MirSemantics.getElem? es n with
    | none => rw [nth_eq, he]; exact h
    | some e =>
      rw [nth_eq, he]
      dsimp only
      cases hM : e.mem with
      | true => exact h
      | false =>
        cases hTy : e.ty with
        | bool =>
          dsimp only
          cases hF : factAt es n with
          | bool b =>
            dsimp only
            cases hB : firstBool b es 0 with
            | none => exact h
            | some r =>
              dsimp only
              exact match firstBool_ok hB, hT.slot he, h with
              | ⟨i, e', h1, h2, h3, h4, h5⟩, ⟨s, h6, h7⟩,
                  ⟨t, s', h8, h9, h10, h11⟩ => by
                rw [Nat.zero_add] at h1
                subst h1
                rw [tysOf_get he, hTy] at h9
                injection h9 with h9
                subst h9
                rw [h6] at h11
                injection h11 with h11
                subst h11
                unfold Entry.Ok at h7
                rw [hM] at h7
                exact match h7, hT.slot h2 with
                | ⟨v, hv, _⟩, ⟨s', h12, h13⟩ => by
                  subst hv
                  unfold Entry.Ok at h13
                  rw [h3] at h13
                  exact match h13 with
                  | ⟨w, hw, _, h14, _⟩ => by
                    subst hw
                    have hv : v = .bool b := by
                      have h15 := factAt_ok hT h6
                      rw [hF] at h15
                      exact h15
                    rw [h5] at h14
                    have hw : w = .bool b := h14
                    subst hv
                    subst hw
                    exact ⟨.bool, _, h8, (tysOf_get h2).trans
                      (congrArg some h4), h10, h12⟩
          | _ => exact h
        | _ => exact h
  | _ => exact h

theorem Tracks.known (hT : TableOk vt m es ρ) {σ : List Loc}
    (h : Tracks tys ls σ (tysOf es) ρ) :
    Tracks tys ls (σ.map (knownLoc es)) (tysOf es) ρ := by
  have hLen : ∀ xs : List Loc, (xs.map (knownLoc es)).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg Nat.succ ih
  refine ⟨(hLen σ).trans h.len, fun {k l} hk => ?_⟩
  rw [AutoV2.getElem?_map] at hk
  cases hl : Trusted.MirSemantics.getElem? σ k with
  | none => rw [hl] at hk; injection hk
  | some l' =>
    rw [hl] at hk
    injection hk with hk
    subst hk
    exact knownLoc_ok hT (h.loc hl)

end

end Anneal.EquivV2
