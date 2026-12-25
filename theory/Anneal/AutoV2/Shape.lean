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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Shim

public section

/-!
# Type shapes (`Anneal.AutoV2.Shape`)

Partial views of `MirTy`. The checker asks for the one shape it can handle, and
an inversion lemma returns the type, so that proofs do not split on every
constructor.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- An integer type. -/
@[expose] def asInt : MirTy → Option (IntWidth × Bool)
  | .int w s => some (w, s)
  | _ => none

/-- The last case of a `match` that treats only integers in another way. A proof
that uses this lemma contains the cases once, and not for every type. -/
theorem match_other {α : Type} {t : MirTy}
    {M : MirTy → (IntWidth → Bool → α) → (MirTy → α) → α}
    {f : IntWidth → Bool → α} {g : MirTy → α}
    (hM : ∀ t f g, asInt t = none → M t f g = g t) (hT : asInt t = none) :
    M t f g = g t := hM t f g hT

theorem asInt_eq {ty : MirTy} {w : IntWidth} {s : Bool}
    (h : asInt ty = some (w, s)) : ty = .int w s := by
  cases ty with
  | int w' s' => injection h with h; injection h with h1 h2; subst h1 h2; rfl
  | _ => injection h

/-- An array of integers. -/
@[expose] def asIntArray : MirTy → Option (IntWidth × Bool × Nat)
  | .array e n =>
    match asInt e with
    | some (w, s) => some (w, s, n)
    | none => none
  | _ => none

theorem asIntArray_eq {ty : MirTy} {w : IntWidth} {s : Bool} {n : Nat}
    (h : asIntArray ty = some (w, s, n)) : ty = .array (.int w s) n := by
  cases ty with
  | array e k =>
    change (match asInt e with
      | some (w, s) => some (w, s, k)
      | none => none) = _ at h
    cases he : asInt e with
    | none => rw [he] at h; injection h
    | some p =>
      cases p with
      | mk w' s' =>
        rw [he] at h
        injection h with h
        injection h with h1 h2
        injection h2 with h2 h3
        subst h1 h2 h3
        rw [asInt_eq he]
  | _ => injection h

/-- A reference type. -/
@[expose] def asRef : MirTy → Option (Mutability × MirTy)
  | .ref mu ty => some (mu, ty)
  | _ => none

theorem asRef_eq {ty pt : MirTy} {mu : Mutability}
    (h : asRef ty = some (mu, pt)) : ty = .ref mu pt := by
  cases ty with
  | ref mu' pt' => injection h with h; injection h with h1 h2; subst h1 h2; rfl
  | _ => injection h

/-- An `Option` type. -/
@[expose] def asOption : MirTy → Option MirTy
  | .option ty => some ty
  | _ => none

theorem asOption_eq {ty t : MirTy} (h : asOption ty = some t) :
    ty = .option t := by
  cases ty with
  | option t' => injection h with h; subst h; rfl
  | _ => injection h

/-- Field types of a struct. -/
@[expose] def asStruct : MirTy → Option (StructLayout × List MirTy)
  | .struct_ l fs => some (l, fs)
  | _ => none

theorem asStruct_eq {ty : MirTy} {l : StructLayout} {fs : List MirTy}
    (h : asStruct ty = some (l, fs)) : ty = .struct_ l fs := by
  cases ty with
  | struct_ l' fs' =>
    injection h with h; injection h with h1 h2; subst h1 h2; rfl
  | _ => injection h

/-- Field types of a tuple. -/
@[expose] def asTuple : MirTy → Option (List MirTy)
  | .tuple fs => some fs
  | _ => none

theorem asTuple_eq {ty : MirTy} {fs : List MirTy}
    (h : asTuple ty = some fs) : ty = .tuple fs := by
  cases ty with
  | tuple fs' => injection h with h; subst h; rfl
  | _ => injection h

/-- Element type of a slice of integers. -/
@[expose] def asIntSlice : MirTy → Option (IntWidth × Bool)
  | .slice e => asInt e
  | _ => none

theorem asIntSlice_eq {ty : MirTy} {w : IntWidth} {s : Bool}
    (h : asIntSlice ty = some (w, s)) : ty = .slice (.int w s) := by
  cases ty with
  | slice e => rw [asInt_eq h]
  | _ => injection h

/-- Element type of a `Vec` of integers. -/
@[expose] def asIntVec : MirTy → Option (IntWidth × Bool)
  | .vec e => asInt e
  | _ => none

theorem asIntVec_eq {ty : MirTy} {w : IntWidth} {s : Bool}
    (h : asIntVec ty = some (w, s)) : ty = .vec (.int w s) := by
  cases ty with
  | vec e => rw [asInt_eq h]
  | _ => injection h

/-- `usize`. -/
@[expose] def isUsize : MirTy → Bool
  | .int .isize false => true
  | _ => false

theorem isUsize_eq {ty : MirTy} (h : isUsize ty = true) :
    ty = .int .isize false := by
  cases ty with
  | int w s => cases w <;> cases s <;> first | rfl | injection h
  | _ => injection h

/-- `bool`. -/
@[expose] def isBoolTy : MirTy → Bool
  | .bool => true
  | _ => false

theorem isBoolTy_eq {ty : MirTy} (h : isBoolTy ty = true) : ty = .bool := by
  cases ty with
  | bool => rfl
  | _ => injection h

/-- `()`. -/
@[expose] def isUnitTy : MirTy → Bool
  | .unit => true
  | _ => false

theorem isUnitTy_eq {ty : MirTy} (h : isUnitTy ty = true) : ty = .unit := by
  cases ty with
  | unit => rfl
  | _ => injection h

/-- `Range<usize>`. -/
@[expose] def isRangeTy : MirTy → Bool
  | .range t => isUsize t
  | _ => false

theorem isRangeTy_eq {ty : MirTy} (h : isRangeTy ty = true) :
    ty = .range (.int .isize false) := by
  cases ty with
  | range t => rw [isUsize_eq h]
  | _ => injection h

/-- A reference to a slice of integers. -/
@[expose] noncomputable def asSliceRef (ty : MirTy) :
    Option (Mutability × IntWidth × Bool) :=
  match asRef ty with
  | some (mu, pt) =>
    match asIntSlice pt with
    | some (w, s) => some (mu, w, s)
    | none => none
  | none => none

theorem asSliceRef_eq {ty : MirTy} {mu : Mutability} {w : IntWidth} {s : Bool}
    (h : asSliceRef ty = some (mu, w, s)) :
    ty = .ref mu (.slice (.int w s)) := by
  unfold asSliceRef at h
  cases h1 : asRef ty with
  | none => rw [h1] at h; injection h
  | some p =>
    exact match p, h1 with
    | (mu', pt), h1 => by
      rw [h1] at h
      dsimp only at h
      cases h2 : asIntSlice pt with
      | none => rw [h2] at h; injection h
      | some q =>
        exact match q, h2 with
        | (w', s'), h2 => by
          rw [h2] at h
          injection h with h
          injection h with e1 h
          injection h with e2 e3
          subst e1
          subst e2
          subst e3
          rw [asRef_eq h1, asIntSlice_eq h2]

end Anneal.AutoV2
