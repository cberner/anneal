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
public import Anneal.MirWp.Reflection
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Shape

public section

/-!
# Items of zipped iterators (`Anneal.AutoV2.Item`)

`next` on a zipped iterator returns an `Option` of a pair, and a `for` loop
takes the pair apart. Moving one component leaves the other (`AS.part`).
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The types of the components, for an `Option` of a pair. -/
@[expose] noncomputable def asItem (ty : MirTy) : Option (MirTy × MirTy) :=
  match asOption ty with
  | none => none
  | some t =>
    match asTuple t with
    | some [t1, t2] => some (t1, t2)
    | _ => none

/-- Which components of a pair in an `Option` the slot still holds. -/
@[expose] def AS.left : AS → Option (Bool × Bool)
  | .val (.variant 1) => some (true, true)
  | .part a b => some (a, b)
  | _ => none

/-- The slot after component `i` was moved out. -/
@[expose] def AS.take (s : AS) (i : Nat) : AS :=
  match s.left with
  | none => .junk
  | some (a, b) => .part (a && !Nat.beq i 0) (b && !Nat.beq i 1)

/-- The type of component `i`, of declared type `fty`, if the slot still holds
it. -/
@[expose] noncomputable def absItem (ty : MirTy) (s : AS) (vi fi i : Nat)
    (pty fty : MirTy) : Option MirTy :=
  match asItem ty, s.left with
  | some (t1, t2), some (a, b) =>
    if Nat.beq vi 1 && Nat.beq fi 0 && MirTy.beq (.tuple [t1, t2]) pty then
      match i with
      | 0 => if a && MirTy.beq t1 fty then some t1 else none
      | 1 => if b && MirTy.beq t2 fty then some t2 else none
      | _ => none
    else none
  | _, _ => none

theorem asItem_eq {ty t1 t2 : MirTy} (h : asItem ty = some (t1, t2)) :
    ty = .option (.tuple [t1, t2]) := by
  unfold asItem at h
  cases h1 : asOption ty with
  | none => rw [h1] at h; injection h
  | some t =>
    rw [h1] at h
    dsimp only at h
    cases h2 : asTuple t with
    | none => rw [h2] at h; injection h
    | some fs =>
      rw [h2] at h
      exact match fs, h, h2 with
      | [], h, _ => by injection h
      | [_], h, _ => by injection h
      | _ :: _ :: _ :: _, h, _ => by injection h
      | [a, b], h, h2 => by
        injection h with h
        injection h with h3 h4
        subst h3
        subst h4
        rw [asOption_eq h1, asTuple_eq h2]

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy}
  {ls : List LocalSlot} {m : MemoryState}

/-- The components that a slot holds. -/
theorem left_ok {t1 t2 : MirTy} {s : AS} {sl : LocalSlot} {a b : Bool}
    (h : SlotOk W B tys ls m (.option (.tuple [t1, t2])) s sl)
    (hs : s.left = some (a, b)) : ∃ o1 o2, sl ≠ .dead ∧
      optionTupleFieldsV2 sl = some [o1, o2] ∧ PartOk W B t1 a o1 ∧
      PartOk W B t2 b o2 := by
  cases s with
  | part a' b' =>
    injection hs with hs
    injection hs with h1 h2
    subst h1
    subst h2
    exact match h with
    | ⟨u1, u2, o1, o2, ht, hsl, h3, h4⟩ => by
      injection ht with ht
      injection ht with ht
      injection ht with e1 ht
      injection ht with e2 _
      subst e1
      subst e2
      subst hsl
      exact ⟨o1, o2, (fun hc => nomatch hc), rfl, h3, h4⟩
  | val c =>
    cases c with
    | variant i =>
      exact match i, hs, h with
      | 1, hs, h => by
        injection hs with hs
        injection hs with h1 h2
        subst h1
        subst h2
        exact match h with
        | ⟨v, hv, hAV, hVar⟩ => by
          subst hv
          exact match ValOk.option_inv hAV with
          | .inl hv => by subst hv; injection hVar with hVar; injection hVar
          | .inr ⟨x, hv, hx⟩ => by
            subst hv
            exact match hx.tuple_inv with
            | ⟨[], _, hF⟩ => hF.elim
            | ⟨[_], _, hF⟩ => hF.2.elim
            | ⟨_ :: _ :: _ :: _, _, hF⟩ => hF.2.2.elim
            | ⟨[v1, v2], he, hF⟩ => by
              subst he
              exact ⟨some v1, some v2, (fun hc => nomatch hc), rfl,
                (fun _ => ⟨v1, rfl, hF.1⟩), (fun _ => ⟨v2, rfl, hF.2.1⟩)⟩
      | 0, hs, _ => by injection hs
      | _ + 2, hs, _ => by injection hs
    | _ => injection hs
  | _ => injection hs

/-- What is left after a move does not depend on the other locals. -/
theorem take_ok {ls' : List LocalSlot} {ty : MirTy} {s : AS} {i : Nat}
    {fs : List (Option Val)}
    (h : SlotOk W B tys ls m ty (s.take i) (.partialTuple fs)) :
    SlotOk W B tys ls' m ty (s.take i) (.partialTuple fs) := by
  unfold AS.take at h
  unfold AS.take
  cases h1 : s.left with
  | none => rw [h1] at h; exact h
  | some q => rw [h1] at h; exact h

/-- Reading component `i`, and how a move changes the slot. -/
theorem read_item {k : LocalId} {i : Nat} {ts : List MirTy} {ty : MirTy}
    {sl : LocalSlot}
    {fs : List (Option Val)} {v : Val} (mv : Bool)
    (hty : Trusted.MirSemantics.getElem? tys k =
      some (.option (.tuple ts)))
    (hl : Trusted.MirSemantics.getElem? ls k = some sl) (hd : sl ≠ .dead)
    (hf : optionTupleFieldsV2 sl = some fs)
    (hi : Trusted.MirSemantics.getElem? ts i = some ty)
    (hv : Trusted.MirSemantics.getElem? fs i = some (some v)) :
    readPlaceV2 tys ls m mv
        ⟨k, [.downcast 1, .field 0 (.tuple ts), .field i ty]⟩ =
      if mv then
        match setElem? fs i none with
        | some fs' =>
          match setElem? ls k (.partialTuple fs') with
          | some ls1 => .ok (ty, some v, ls1, m)
          | none => .error .unsupported
        | none => .error .unsupported
      else .ok (ty, some v, ls, m) := by
  have hR : readOptionTupleFieldV2 ls m mv k (.option (.tuple ts)) sl
      (ts, false, i, ty) =
      if mv then
        match setElem? fs i none with
        | some fs' =>
          match setElem? ls k (.partialTuple fs') with
          | some ls1 => .ok (ty, some v, ls1, m)
          | none => .error .unsupported
        | none => .error .unsupported
      else .ok (ty, some v, ls, m) := by
    unfold readOptionTupleFieldV2
    dsimp only
    rw [mirTy_beq_refl]
    unfold optionTupleViewV2
    rw [hf]
    change (match Trusted.MirSemantics.getElem? ts i with
      | none => Except.error FaultKind.unsupported
      | some ty' => _) = _
    rw [hi]
    dsimp only
    rw [mirTy_beq_refl, hv]
    cases mv <;> rfl
  unfold readPlaceV2
  rw [hty, hl]
  cases sl with
  | dead => exact absurd rfl hd
  | _ => exact hR

/-- What `absItem` finds, and what is left after a move. -/
theorem absItem_ok {tk ty pty fty : MirTy} {s : AS} {sl : LocalSlot}
    {vi fi i : Nat} (hOk : SlotOk W B tys ls m tk s sl)
    (ha : absItem tk s vi fi i pty fty = some ty) :
    ∃ t1 t2 fs v fs', tk = .option (.tuple [t1, t2]) ∧ vi = 1 ∧ fi = 0 ∧
      pty = .tuple [t1, t2] ∧ fty = ty ∧ sl ≠ .dead ∧
      optionTupleFieldsV2 sl = some fs ∧
      Trusted.MirSemantics.getElem? [t1, t2] i = some ty ∧
      Trusted.MirSemantics.getElem? fs i = some (some v) ∧
      ValOk B W ty v ∧ Trusted.MirSemantics.setElem? fs i none = some fs' ∧
      SlotOk W B tys ls m tk (s.take i) (.partialTuple fs') := by
  unfold absItem at ha
  cases h1 : asItem tk with
  | none => rw [h1] at ha; injection ha
  | some q =>
    exact match q, h1 with
    | (t1, t2), h1 => by
      rw [h1] at ha
      cases h2 : s.left with
      | none => rw [h2] at ha; injection ha
      | some r =>
        exact match r, h2 with
        | (a, b), h2 => by
          rw [h2] at ha
          dsimp only at ha
          cases hg : (Nat.beq vi 1 && Nat.beq fi 0 &&
              MirTy.beq (.tuple [t1, t2]) pty) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            have g1 := bool_and_left hg
            have e1 := nat_eq_of_beq (bool_and_left g1)
            have e2 := nat_eq_of_beq (bool_and_right g1)
            have e3 := mirTy_beq_sound _ _ (bool_and_right hg)
            have e4 := asItem_eq h1
            subst e1
            subst e2
            subst e3
            subst e4
            have hTake : s.take i =
                .part (a && !Nat.beq i 0) (b && !Nat.beq i 1) := by
              unfold AS.take
              rw [h2]
            exact match left_ok hOk h2 with
            | ⟨o1, o2, hd, hf, hP1, hP2⟩ => by
              exact match i, ha, hTake with
              | 0, ha, hTake => by
                cases h3 : (a && MirTy.beq t1 fty) with
                | false => rw [h3] at ha; injection ha
                | true =>
                  rw [h3] at ha
                  injection ha with ha
                  subst ha
                  exact match hP1 (bool_and_left h3) with
                  | ⟨v, hv, hV⟩ => by
                    refine ⟨t1, t2, _, v, [none, o2], rfl, rfl, rfl, rfl,
                      (mirTy_beq_sound _ _ (bool_and_right h3)).symm, hd, hf,
                      rfl, congrArg some hv, hV, rfl, ?_⟩
                    rw [hTake]
                    refine ⟨t1, t2, none, o2, rfl, rfl, ?_, ?_⟩
                    · intro hc
                      cases a <;> injection hc
                    · intro hc
                      exact hP2 (bool_and_left hc)
              | 1, ha, hTake => by
                cases h3 : (b && MirTy.beq t2 fty) with
                | false => rw [h3] at ha; injection ha
                | true =>
                  rw [h3] at ha
                  injection ha with ha
                  subst ha
                  exact match hP2 (bool_and_left h3) with
                  | ⟨v, hv, hV⟩ => by
                    refine ⟨t1, t2, _, v, [o1, none], rfl, rfl, rfl, rfl,
                      (mirTy_beq_sound _ _ (bool_and_right h3)).symm, hd, hf,
                      rfl, congrArg some hv, hV, rfl, ?_⟩
                    rw [hTake]
                    refine ⟨t1, t2, o1, none, rfl, rfl, ?_, ?_⟩
                    · intro hc
                      exact hP1 (bool_and_left hc)
                    · intro hc
                      cases b <;> injection hc
              | _ + 2, ha, _ => by injection ha

end

end Anneal.AutoV2
