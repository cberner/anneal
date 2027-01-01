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
public import Anneal.EquivV2.Table

public section

/-!
# How the value of an entry was computed (`Anneal.EquivV2.Keys`)

These functions recognize loads and borrows through a pointer.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Entry `n`, if it is not in memory. -/
@[expose] noncomputable def valueAt (es : List Entry) (n : Nat) :
    Option Entry :=
  match nth es n with
  | some e =>
    match e.mem with
    | false => some e
    | true => none
  | none => none

/-- What a reference points to. -/
@[expose] def pointee : MirTy → Option MirTy
  | .ref _ pt => some pt
  | _ => none

/-- What the reference in entry `n` points to. -/
@[expose] noncomputable def refAt (es : List Entry) (n : Nat) : Option MirTy :=
  match valueAt es n with
  | some e => pointee e.ty
  | none => none

/-- The projections after a dereference. -/
@[expose] def afterDeref : List ProjectionElem → Option (List ProjectionElem)
  | .deref :: ps => some ps
  | _ => none

/-- The pointer through which an operand is read, and where it is behind it. -/
@[expose] def readsOp : Operand → Option (Nat × List ProjectionElem)
  | .copy pl =>
    match afterDeref pl.projection with
    | some ps => some (pl.localId, ps)
    | none => none
  | _ => none

/-- `readsOp` for a right-hand side that only reads an operand. -/
@[expose] def reads : Rvalue → Option (Nat × List ProjectionElem)
  | .use a => readsOp a
  | _ => none

/-- The pointer through which the value of an entry was borrowed, and the place
that was borrowed behind it. -/
@[expose] def borrows (e : Entry) : Option (Nat × List ProjectionElem) :=
  match e.key with
  | some (.ref _ pl, _) =>
    match afterDeref pl.projection with
    | some ps => some (pl.localId, ps)
    | none => none
  | _ => none

/-- The local that the value of an entry refers to. -/
@[expose] def refersTo (e : Entry) : Option Nat :=
  match e.key with
  | some (.ref _ pl, _) =>
    match pl.projection with
    | [] => some pl.localId
    | _ => none
  | _ => none

/-- The entry that the first argument reads. -/
@[expose] def firstArg : List Operand → Option Nat
  | .copy pl :: _ =>
    match pl.projection with
    | [] => some pl.localId
    | _ => none
  | _ => none

/-- Go from entry to entry, at most `n` times. -/
@[expose] noncomputable def follow (step : Nat → Option Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    match step x with
    | some z => follow step n z
    | none => x

/-- What each step keeps is true of the last entry. -/
theorem follow_ok {step : Nat → Option Nat} {P : Nat → Prop}
    (h : ∀ {x z : Nat}, step x = some z → P x → P z) :
    ∀ (n : Nat) {x : Nat}, P x → P (follow step n x)
  | 0, _, hx => hx
  | n + 1, x, hx => by
    have hE : follow step (n + 1) x =
      match step x with
      | some z => follow step n z
      | none => x := rfl
    rw [hE]
    cases hs : step x with
    | none => exact hx
    | some z => exact follow_ok h n (h hs hx)

section
variable {es : List Entry} {n : Nat} {e : Entry} {pt t : MirTy}
  {ps qs : List ProjectionElem}

theorem valueAt_inv (h : valueAt es n = some e) :
    Trusted.MirSemantics.getElem? es n = some e ∧ e.mem = false := by
  unfold valueAt at h
  rw [nth_eq] at h
  cases he : Trusted.MirSemantics.getElem? es n with
  | none => rw [he] at h; injection h
  | some e' =>
    rw [he] at h
    dsimp only at h
    cases hM : e'.mem with
    | true => rw [hM] at h; injection h
    | false =>
      rw [hM] at h
      injection h with h
      subst h
      exact ⟨rfl, hM⟩

theorem pointee_inv (h : pointee t = some pt) : ∃ mu, t = .ref mu pt := by
  cases t with
  | ref mu pt' => injection h with h; subst h; exact ⟨mu, rfl⟩
  | _ => injection h

theorem refAt_inv (h : refAt es n = some pt) :
    ∃ e mu, Trusted.MirSemantics.getElem? es n = some e ∧ e.mem = false ∧
      e.ty = .ref mu pt := by
  unfold refAt at h
  cases he : valueAt es n with
  | none => rw [he] at h; injection h
  | some e =>
    rw [he] at h
    exact match valueAt_inv he, pointee_inv h with
    | ⟨h1, h2⟩, ⟨mu, h3⟩ => ⟨e, mu, h1, h2, h3⟩

theorem afterDeref_inv (h : afterDeref qs = some ps) : qs = .deref :: ps := by
  cases qs with
  | nil => injection h
  | cons q qs =>
    cases q with
    | deref => injection h with h; rw [h]
    | _ => injection h

theorem place_inv {pl : Place} {x : Nat}
    (h : (match afterDeref pl.projection with
      | some ps => some (pl.localId, ps)
      | none => none) = some (x, ps)) : pl = ⟨x, .deref :: ps⟩ := by
  exact match pl, h with
  | ⟨k, qs⟩, h => by
    dsimp only at h
    cases hq : afterDeref qs with
    | none => rw [hq] at h; injection h
    | some rs =>
      rw [hq] at h
      injection h with h
      injection h with h1 h2
      subst h1
      subst h2
      rw [afterDeref_inv hq]

theorem readsOp_inv {a : Operand} {x : Nat} (h : readsOp a = some (x, ps)) :
    a = .copy ⟨x, .deref :: ps⟩ := by
  cases a with
  | copy pl => rw [place_inv h]
  | _ => injection h

theorem reads_inv {rv : Rvalue} {x : Nat} (h : reads rv = some (x, ps)) :
    rv = .use (.copy ⟨x, .deref :: ps⟩) := by
  cases rv with
  | use a => rw [readsOp_inv h]
  | _ => injection h

theorem borrows_inv {x : Nat} (h : borrows e = some (x, ps)) :
    ∃ mu st, e.key = some (.ref mu ⟨x, .deref :: ps⟩, st) := by
  unfold borrows at h
  cases hk : e.key with
  | none => rw [hk] at h; injection h
  | some q =>
    exact match q, hk with
    | (rv, st), hk => by
      rw [hk] at h
      cases rv with
      | ref mu pl => rw [place_inv h]; exact ⟨mu, st, rfl⟩
      | _ => injection h

theorem noProjection_inv {pl : Place} {k : Nat}
    (h : (match pl.projection with
      | [] => some pl.localId
      | _ => none) = some k) : pl = ⟨k, []⟩ := by
  exact match pl, h with
  | ⟨_, []⟩, h => by injection h with h; rw [← h]
  | ⟨_, _ :: _⟩, h => nomatch h

theorem refersTo_inv {k : Nat} (h : refersTo e = some k) :
    ∃ mu st, e.key = some (.ref mu ⟨k, []⟩, st) := by
  unfold refersTo at h
  cases hk : e.key with
  | none => rw [hk] at h; injection h
  | some q =>
    exact match q, hk with
    | (rv, st), hk => by
      rw [hk] at h
      cases rv with
      | ref mu pl => rw [noProjection_inv h]; exact ⟨mu, st, rfl⟩
      | _ => injection h

theorem firstArg_inv {as : List Operand} {k : Nat} (h : firstArg as = some k) :
    ∃ rest, as = .copy ⟨k, []⟩ :: rest := by
  cases as with
  | nil => injection h
  | cons a rest =>
    cases a with
    | copy pl => rw [noProjection_inv h]; exact ⟨rest, rfl⟩
    | _ => injection h

end

end Anneal.EquivV2
