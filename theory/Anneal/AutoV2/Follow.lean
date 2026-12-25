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
public import Init.Tactics
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Shim

public section

/-!
# Following a computation (`Anneal.AutoV2.Follow`)

`Gives P x` says that every result of the computation `x` satisfies `P`. The
lemmas follow `x` from one `if` or `match` to the next. Each argument `M` stands
for a `match` of the semantics, which Lean finds by unification.

A proof that splits a hypothesis about `x` contains `x` once for each branch. A
proof with these lemmas contains each part of `x` once, so it takes less memory
in the audit of a target.

For the same reason, many proofs of the checkers use the tactic `induction` to
split a value, although they need no induction hypothesis. For a type without
recursive cases it leaves the same goals as `cases`, but its proof contains the
statement once, and not once more for each case.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics

/-- Every result of `x` satisfies `P`. -/
@[expose] def Gives {α : Type} (P : α → Prop) (x : Except FaultKind α) : Prop :=
  ∀ v, x = .ok v → P v

/-- The pointer in a thin reference. -/
@[expose] def asPtr : Val → Option PtrVal
  | .ptr p => some p
  | _ => none

/-- The pointer and the length in a reference to a slice. -/
@[expose] def asSlicePtr : Val → Option (PtrVal × UInt64)
  | .slicePtr p n => some (p, n)
  | _ => none

/-- Whether a value is a thin reference or one to a slice. -/
@[expose] def isRefVal : Val → Bool
  | .ptr _ | .slicePtr _ _ => true
  | _ => false

namespace Gives

variable {α β γ δ A B C D : Type} {P : α → Prop}

theorem error {k : FaultKind} : Gives P (.error k) := fun _ h => nomatch h

theorem ok {v : α} (h : P v) : Gives P (.ok v) := fun w e => by
  injection e with e
  exact e ▸ h

/-- A property that does not depend on the result. -/
theorem const {Q : Prop} {x : Except FaultKind α} (h : Q) :
    Gives (fun _ => Q) x := fun _ _ => h

theorem ite {c : Bool} {x y : Except FaultKind α} (h : Gives P x)
    (h' : Gives P y) : Gives P (if c = true then x else y) := by
  cases c with
  | true => exact h
  | false => exact h'

/-- An `if` that takes its second branch. -/
theorem skip {c : Bool} {x y : Except FaultKind α} (hc : c = false)
    (h : Gives P y) : Gives P (if c = true then x else y) := by
  subst hc
  exact h

/-- An `if` whose first branch fails. -/
theorem guard {c : Bool} {k : FaultKind} {x : Except FaultKind α}
    (h : c = false → Gives P x) :
    Gives P (if c = true then .error k else x) := by
  cases c with
  | true => exact error
  | false => exact h rfl

/-- Replace what a `match` with two cases looks at. -/
theorem at2 {M : β → A → B → Except FaultKind α} {x y : β} {a : A} {b : B}
    (hx : x = y) (h : Gives P (M y a b)) : Gives P (M x a b) := hx ▸ h

/-- The type and the slot of a local, for a `match` with three cases. -/
theorem locals {M : β → γ → A → B → C → Except FaultKind α} {x x' : β}
    {y y' : γ} {a : A} {b : B} {c : C} (hx : x = x') (hy : y = y')
    (h : Gives P (M x' y' a b c)) : Gives P (M x y a b c) := hx ▸ hy ▸ h

section
variable {M : Except FaultKind β → A → B → Except FaultKind α}
  {x : Except FaultKind β} {a : A} {b : B}

theorem exc (h : ∀ k, Gives P (M (.error k) a b))
    (h' : ∀ v, Gives P (M (.ok v) a b)) : Gives P (M x a b) := by
  cases x with
  | error k => exact h k
  | ok v => exact h' v

/-- `exc` with what is known about the results of `x`. -/
theorem bind {Q : β → Prop} (hx : Gives Q x) (h : ∀ k, Gives P (M (.error k) a b))
    (h' : ∀ v, Q v → Gives P (M (.ok v) a b)) : Gives P (M x a b) := by
  cases x with
  | error k => exact h k
  | ok v => exact h' v (hx v rfl)

/-- `exc` with the result of `x`. -/
theorem excEq (h : ∀ k, Gives P (M (.error k) a b))
    (h' : ∀ v, x = .ok v → Gives P (M (.ok v) a b)) : Gives P (M x a b) := by
  cases x with
  | error k => exact h k
  | ok v => exact h' v rfl

end

theorem exc2 {M : Except FaultKind (β × γ) → A → B → Except FaultKind α}
    {x : Except FaultKind (β × γ)} {a : A} {b : B}
    (h : ∀ k, Gives P (M (.error k) a b))
    (h' : ∀ u v, Gives P (M (.ok (u, v)) a b)) : Gives P (M x a b) := by
  cases x with
  | error k => exact h k
  | ok q => exact h' q.1 q.2

theorem exc3 {M : Except FaultKind (β × γ × δ) → A → B → Except FaultKind α}
    {x : Except FaultKind (β × γ × δ)} {a : A} {b : B}
    (h : ∀ k, Gives P (M (.error k) a b))
    (h' : ∀ u v w, Gives P (M (.ok (u, v, w)) a b)) : Gives P (M x a b) := by
  cases x with
  | error k => exact h k
  | ok q => exact h' q.1 q.2.1 q.2.2

section
variable {M : Option β → A → B → Except FaultKind α} {x : Option β} {a : A}
  {b : B}

theorem opt (h : Gives P (M none a b)) (h' : ∀ v, Gives P (M (some v) a b)) :
    Gives P (M x a b) := by
  cases x with
  | none => exact h
  | some v => exact h' v

/-- `opt` with the value of `x`. -/
theorem optEq (h : Gives P (M none a b))
    (h' : ∀ v, x = some v → Gives P (M (some v) a b)) : Gives P (M x a b) := by
  cases x with
  | none => exact h
  | some v => exact h' v rfl

end

/-- A `match` with the cases `none, _`, then `_, .error _`, and then
`some _, .ok (_, _)`. -/
theorem optExc
    {M : Option β → Except FaultKind (γ × δ) → A → B → C → Except FaultKind α}
    {x : Option β} {y : Except FaultKind (γ × δ)} {a : A} {b : B} {c : C}
    (h1 : ∀ y, Gives P (M none y a b c))
    (h2 : ∀ l k, Gives P (M (some l) (.error k) a b c))
    (h3 : ∀ l u v, Gives P (M (some l) (.ok (u, v)) a b c)) :
    Gives P (M x y a b c) := by
  cases x with
  | none => exact h1 y
  | some l =>
    cases y with
    | error k => exact h2 l k
    | ok q => exact h3 l q.1 q.2

/-- `optExc` if the second computation has a known result. -/
theorem optOk
    {M : Option β → Except FaultKind (γ × δ) → A → B → C → Except FaultKind α}
    {x : Option β} {y : Except FaultKind (γ × δ)} {u : γ} {v : δ} {a : A} {b : B}
    {c : C} (hy : y = .ok (u, v)) (h1 : Gives P (M none (.ok (u, v)) a b c))
    (h2 : ∀ l, Gives P (M (some l) (.ok (u, v)) a b c)) :
    Gives P (M x y a b c) := by
  subst hy
  cases x with
  | none => exact h1
  | some l => exact h2 l

/-- A `match` on the type and the slot of a local, of which the first case is a
dead local and the last one a missing local. -/
theorem slot
    {M : Option MirTy → Option LocalSlot → A →
      (MirTy → LocalSlot → Except FaultKind α) → B → Except FaultKind α}
    {x : Option MirTy} {y : Option LocalSlot} {a : A}
    {f : MirTy → LocalSlot → Except FaultKind α} {b : B}
    (hM : ∀ t s a f b, s ≠ .dead → M (some t) (some s) a f b = f t s)
    (h1 : ∀ t, Gives P (M (some t) (some .dead) a f b))
    (h2 : ∀ y, Gives P (M none y a f b))
    (h3 : ∀ t, Gives P (M (some t) none a f b)) (h : ∀ t s, Gives P (f t s)) :
    Gives P (M x y a f b) := by
  cases x with
  | none => exact h2 y
  | some t =>
    cases y with
    | none => exact h3 t
    | some s =>
      cases s with
      | dead => exact h1 t
      | _ =>
        refine (congrArg (Gives P) (hM t _ a f b ?_)).mpr (h t _)
        exact fun h => nomatch h

/-- A `match` on the value of a thin reference that was read. -/
theorem ptr
    {M : Except FaultKind (Option Val) → A → B →
      (PtrVal → Except FaultKind α) → (Val → Except FaultKind α) →
      Except FaultKind α}
    {x : Except FaultKind (Option Val)} {a : A} {b : B}
    {f : PtrVal → Except FaultKind α} {g : Val → Except FaultKind α}
    (hM : ∀ v a b f g, asPtr v = none → M (.ok (some v)) a b f g = g v)
    (h1 : ∀ k, Gives P (M (.error k) a b f g))
    (h2 : Gives P (M (.ok none) a b f g))
    (h3 : ∀ p, Gives P (M (.ok (some (.ptr p))) a b f g))
    (h4 : ∀ v, Gives P (g v)) : Gives P (M x a b f g) := by
  cases x with
  | error k => exact h1 k
  | ok o =>
    cases o with
    | none => exact h2
    | some v =>
      cases hV : asPtr v with
      | none => rw [hM v a b f g hV]; exact h4 v
      | some p =>
        cases v with
        | ptr q => exact h3 q
        | _ => injection hV

/-- A `match` on the value of a reference to a slice that was read. -/
theorem slicePtr
    {M : Except FaultKind (Option Val) → A → B →
      (PtrVal → UInt64 → Except FaultKind α) → (Val → Except FaultKind α) →
      Except FaultKind α}
    {x : Except FaultKind (Option Val)} {a : A} {b : B}
    {f : PtrVal → UInt64 → Except FaultKind α}
    {g : Val → Except FaultKind α}
    (hM : ∀ v a b f g, asSlicePtr v = none → M (.ok (some v)) a b f g = g v)
    (h1 : ∀ k, Gives P (M (.error k) a b f g))
    (h2 : Gives P (M (.ok none) a b f g))
    (h3 : ∀ p n, Gives P (M (.ok (some (.slicePtr p n))) a b f g))
    (h4 : ∀ v, Gives P (g v)) : Gives P (M x a b f g) := by
  cases x with
  | error k => exact h1 k
  | ok o =>
    cases o with
    | none => exact h2
    | some v =>
      cases hV : asSlicePtr v with
      | none => rw [hM v a b f g hV]; exact h4 v
      | some p =>
        cases v with
        | slicePtr q n => exact h3 q n
        | _ => injection hV

end Gives

/-- `F` maps the result of `x` to that of `y`, and a fault to the same fault. The
lemmas in this namespace follow `x` and `y`, which take the same branches. -/
@[expose] def Maps {α β : Type} (F : Except FaultKind α → Except FaultKind β)
    (x : Except FaultKind α) (y : Except FaultKind β) : Prop := y = F x

namespace Maps

variable {α β γ δ E A B C D : Type}
  {F : Except FaultKind α → Except FaultKind β}

theorem refl {x : Except FaultKind α} : Maps F x (F x) := rfl

theorem ite {c : Bool} {x y : Except FaultKind α} {x' y' : Except FaultKind β}
    (h : Maps F x x') (h' : Maps F y y') :
    Maps F (if c = true then x else y) (if c = true then x' else y') := by
  cases c with
  | true => exact h
  | false => exact h'

/-- Replace what a `match` with two cases looks at. -/
theorem at2 {M : γ → A → B → Except FaultKind α}
    {N : γ → C → D → Except FaultKind β} {x x' y : γ} {a : A} {b : B} {c : C}
    {d : D} (hx : x = y) (hx' : x' = y) (h : Maps F (M y a b) (N y c d)) :
    Maps F (M x a b) (N x' c d) := by
  subst hx
  subst hx'
  exact h

/-- An `if` that takes its second branch. -/
theorem skip {c : Bool} {x y : Except FaultKind α} {x' y' : Except FaultKind β}
    (hc : c = false) (h : Maps F y y') :
    Maps F (if c = true then x else y) (if c = true then x' else y') := by
  subst hc
  exact h

theorem exc {M : Except FaultKind γ → A → B → Except FaultKind α}
    {N : Except FaultKind γ → C → D → Except FaultKind β}
    {x : Except FaultKind γ} {a : A} {b : B} {c : C} {d : D}
    (h : ∀ k, Maps F (M (.error k) a b) (N (.error k) c d))
    (h' : ∀ v, Maps F (M (.ok v) a b) (N (.ok v) c d)) :
    Maps F (M x a b) (N x c d) := by
  cases x with
  | error k => exact h k
  | ok v => exact h' v

theorem exc2 {M : Except FaultKind (γ × δ) → A → B → Except FaultKind α}
    {N : Except FaultKind (γ × δ) → C → D → Except FaultKind β}
    {x : Except FaultKind (γ × δ)} {a : A} {b : B} {c : C} {d : D}
    (h : ∀ k, Maps F (M (.error k) a b) (N (.error k) c d))
    (h' : ∀ u v, Maps F (M (.ok (u, v)) a b) (N (.ok (u, v)) c d)) :
    Maps F (M x a b) (N x c d) := by
  cases x with
  | error k => exact h k
  | ok q => exact h' q.1 q.2

theorem opt {M : Option γ → A → B → Except FaultKind α}
    {N : Option γ → C → D → Except FaultKind β} {x : Option γ} {a : A}
    {b : B} {c : C} {d : D} (h : Maps F (M none a b) (N none c d))
    (h' : ∀ v, Maps F (M (some v) a b) (N (some v) c d)) :
    Maps F (M x a b) (N x c d) := by
  cases x with
  | none => exact h
  | some v => exact h' v

/-- A `match` on the type and the slot of a local, of which the first case is a
dead local. The two locals have the same type and the same slot. -/
theorem slot
    {M : Option MirTy → Option LocalSlot → A →
      (MirTy → LocalSlot → Except FaultKind α) → B → Except FaultKind α}
    {N : Option MirTy → Option LocalSlot → C →
      (MirTy → LocalSlot → Except FaultKind β) → D → Except FaultKind β}
    {x x' : Option MirTy} {y y' : Option LocalSlot} {t : MirTy} {s : LocalSlot}
    {a : A} {b : B} {c : C} {d : D} {f : MirTy → LocalSlot → Except FaultKind α}
    {g : MirTy → LocalSlot → Except FaultKind β}
    (hx : x = some t) (hy : y = some s) (hx' : x' = some t)
    (hy' : y' = some s)
    (hM : ∀ t s a f b, s ≠ .dead → M (some t) (some s) a f b = f t s)
    (hN : ∀ t s c g d, s ≠ .dead → N (some t) (some s) c g d = g t s)
    (h0 : Maps F (M (some t) (some .dead) a f b) (N (some t) (some .dead) c g d))
    (h : Maps F (f t s) (g t s)) : Maps F (M x y a f b) (N x' y' c g d) := by
  subst hx
  subst hy
  subst hx'
  subst hy'
  cases s with
  | dead => exact h0
  | _ =>
    refine (hN t _ c g d ?_).trans (h.trans (congrArg F
      (hM t _ a f b ?_).symm)) <;> exact fun h => nomatch h

theorem ptr
    {M : Except FaultKind (Option Val) → A → B →
      (PtrVal → Except FaultKind α) → (Val → Except FaultKind α) →
      Except FaultKind α}
    {N : Except FaultKind (Option Val) → C → D →
      (PtrVal → Except FaultKind β) → (Val → Except FaultKind β) →
      Except FaultKind β}
    {x : Except FaultKind (Option Val)} {a : A} {b : B} {c : C} {d : D}
    {f : PtrVal → Except FaultKind α} {g : Val → Except FaultKind α}
    {f' : PtrVal → Except FaultKind β} {g' : Val → Except FaultKind β}
    (hM : ∀ v a b f g, asPtr v = none → M (.ok (some v)) a b f g = g v)
    (hN : ∀ v c d f g, asPtr v = none → N (.ok (some v)) c d f g = g v)
    (h1 : ∀ k, Maps F (M (.error k) a b f g) (N (.error k) c d f' g'))
    (h2 : Maps F (M (.ok none) a b f g) (N (.ok none) c d f' g'))
    (h3 : ∀ p, Maps F (M (.ok (some (.ptr p))) a b f g)
      (N (.ok (some (.ptr p))) c d f' g'))
    (h4 : ∀ v, Maps F (g v) (g' v)) :
    Maps F (M x a b f g) (N x c d f' g') := by
  cases x with
  | error k => exact h1 k
  | ok o =>
    cases o with
    | none => exact h2
    | some v =>
      cases hV : asPtr v with
      | none => rw [hM v a b f g hV, hN v c d f' g' hV]; exact h4 v
      | some p =>
        cases v with
        | ptr q => exact h3 q
        | _ => injection hV

theorem exc3 {M : Except FaultKind (γ × δ × E) → A → B → Except FaultKind α}
    {N : Except FaultKind (γ × δ × E) → C → D → Except FaultKind β}
    {x : Except FaultKind (γ × δ × E)} {a : A} {b : B} {c : C} {d : D}
    (h : ∀ k, Maps F (M (.error k) a b) (N (.error k) c d))
    (h' : ∀ u v w, Maps F (M (.ok (u, v, w)) a b) (N (.ok (u, v, w)) c d)) :
    Maps F (M x a b) (N x c d) := by
  cases x with
  | error k => exact h k
  | ok q => exact h' q.1 q.2.1 q.2.2

/-- A `match` with the cases `none, _`, then `some _, .error _`, and then
`some _, .ok (_, _)`. -/
theorem optExc {A₃ C₃ : Type}
    {M : Option E → Except FaultKind (γ × δ) → A → B → A₃ → Except FaultKind α}
    {N : Option E → Except FaultKind (γ × δ) → C → D → C₃ → Except FaultKind β}
    {x : Option E} {y : Except FaultKind (γ × δ)} {a : A} {b : B} {a₃ : A₃}
    {c : C} {d : D} {c₃ : C₃}
    (h1 : ∀ y, Maps F (M none y a b a₃) (N none y c d c₃))
    (h2 : ∀ l k, Maps F (M (some l) (.error k) a b a₃)
      (N (some l) (.error k) c d c₃))
    (h3 : ∀ l u v, Maps F (M (some l) (.ok (u, v)) a b a₃)
      (N (some l) (.ok (u, v)) c d c₃)) :
    Maps F (M x y a b a₃) (N x y c d c₃) := by
  cases x with
  | none => exact h1 y
  | some l =>
    cases y with
    | error k => exact h2 l k
    | ok q => exact h3 l q.1 q.2

/-- A `match` on the value of a reference that was read, which may be thin or
to a slice. -/
theorem anyPtr
    {M : Except FaultKind (Option Val) → A → B →
      (PtrVal → UInt64 → Except FaultKind α) → (PtrVal → Except FaultKind α) →
      (Val → Except FaultKind α) → Except FaultKind α}
    {N : Except FaultKind (Option Val) → C → D →
      (PtrVal → UInt64 → Except FaultKind β) → (PtrVal → Except FaultKind β) →
      (Val → Except FaultKind β) → Except FaultKind β}
    {x : Except FaultKind (Option Val)} {a : A} {b : B} {c : C} {d : D}
    {e : PtrVal → UInt64 → Except FaultKind α}
    {f : PtrVal → Except FaultKind α} {g : Val → Except FaultKind α}
    {e' : PtrVal → UInt64 → Except FaultKind β}
    {f' : PtrVal → Except FaultKind β} {g' : Val → Except FaultKind β}
    (hM : ∀ v a b e f g, isRefVal v = false →
      M (.ok (some v)) a b e f g = g v)
    (hN : ∀ v c d e f g, isRefVal v = false →
      N (.ok (some v)) c d e f g = g v)
    (h1 : ∀ k, Maps F (M (.error k) a b e f g) (N (.error k) c d e' f' g'))
    (h2 : Maps F (M (.ok none) a b e f g) (N (.ok none) c d e' f' g'))
    (h3 : ∀ p n, Maps F (M (.ok (some (.slicePtr p n))) a b e f g)
      (N (.ok (some (.slicePtr p n))) c d e' f' g'))
    (h4 : ∀ p, Maps F (M (.ok (some (.ptr p))) a b e f g)
      (N (.ok (some (.ptr p))) c d e' f' g'))
    (h5 : ∀ v, Maps F (g v) (g' v)) :
    Maps F (M x a b e f g) (N x c d e' f' g') := by
  cases x with
  | error k => exact h1 k
  | ok o =>
    cases o with
    | none => exact h2
    | some v =>
      cases hV : isRefVal v with
      | false =>
        rw [hM v a b e f g hV, hN v c d e' f' g' hV]
        exact h5 v
      | true =>
        cases v with
        | ptr p => exact h4 p
        | slicePtr p n => exact h3 p n
        | _ => injection hV

theorem slicePtr
    {M : Except FaultKind (Option Val) → A → B →
      (PtrVal → UInt64 → Except FaultKind α) → (Val → Except FaultKind α) →
      Except FaultKind α}
    {N : Except FaultKind (Option Val) → C → D →
      (PtrVal → UInt64 → Except FaultKind β) → (Val → Except FaultKind β) →
      Except FaultKind β}
    {x : Except FaultKind (Option Val)} {a : A} {b : B} {c : C} {d : D}
    {f : PtrVal → UInt64 → Except FaultKind α} {g : Val → Except FaultKind α}
    {f' : PtrVal → UInt64 → Except FaultKind β}
    {g' : Val → Except FaultKind β}
    (hM : ∀ v a b f g, asSlicePtr v = none → M (.ok (some v)) a b f g = g v)
    (hN : ∀ v c d f g, asSlicePtr v = none → N (.ok (some v)) c d f g = g v)
    (h1 : ∀ k, Maps F (M (.error k) a b f g) (N (.error k) c d f' g'))
    (h2 : Maps F (M (.ok none) a b f g) (N (.ok none) c d f' g'))
    (h3 : ∀ p n, Maps F (M (.ok (some (.slicePtr p n))) a b f g)
      (N (.ok (some (.slicePtr p n))) c d f' g'))
    (h4 : ∀ v, Maps F (g v) (g' v)) :
    Maps F (M x a b f g) (N x c d f' g') := by
  cases x with
  | error k => exact h1 k
  | ok o =>
    cases o with
    | none => exact h2
    | some v =>
      cases hV : asSlicePtr v with
      | none => rw [hM v a b f g hV, hN v c d f' g' hV]; exact h4 v
      | some q =>
        cases v with
        | slicePtr p n => exact h3 p n
        | _ => injection hV

/-- A `match` with the cases `.error _`, `.ok none` and `.ok (some _)`. -/
theorem excOpt {A₃ C₃ : Type}
    {M : Except FaultKind (Option γ) → A → B → A₃ → Except FaultKind α}
    {N : Except FaultKind (Option γ) → C → D → C₃ → Except FaultKind β}
    {x : Except FaultKind (Option γ)} {a : A} {b : B} {a₃ : A₃} {c : C} {d : D}
    {c₃ : C₃} (h1 : ∀ k, Maps F (M (.error k) a b a₃) (N (.error k) c d c₃))
    (h2 : Maps F (M (.ok none) a b a₃) (N (.ok none) c d c₃))
    (h3 : ∀ v, Maps F (M (.ok (some v)) a b a₃) (N (.ok (some v)) c d c₃)) :
    Maps F (M x a b a₃) (N x c d c₃) := by
  cases x with
  | error k => exact h1 k
  | ok o =>
    cases o with
    | none => exact h2
    | some v => exact h3 v

end Maps

end Anneal.AutoV2
