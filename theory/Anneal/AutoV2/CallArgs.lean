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
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Buffer
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.CellRef
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Operand
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Aggregate

public section

/-!
# Arguments of a call (`Anneal.AutoV2.CallArgs`)

An argument may point into the snapshot of the caller, or be a shared
reference to one of its locals. For the callee both are part of the memory
that it starts from.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A shared reference of type `ty` to local `k` can be passed to a callee. -/
@[expose] noncomputable def ownArgOk (st : List AS) (ty : MirTy)
    (k : LocalId) : Bool :=
  match asRef ty, Trusted.MirSemantics.getElem? st k with
  | some (.shared, pt), some (.cell _) =>
    match pointeeLeaves pt with
    | some (_, ls) => flatLeaves ls
    | none => false
  | _, _ => false

/-- A shared reference of type `ty` to local array `k`, as a slice, can be
passed to a callee. -/
@[expose] noncomputable def ownSliceArgOk (st : List AS) (ty : MirTy)
    (k : LocalId) : Bool :=
  match asSliceRef ty, Trusted.MirSemantics.getElem? st k with
  | some (.shared, _, _), some (.cell _) => true
  | _, _ => false

/-- The argument can be passed to a callee. -/
@[expose] noncomputable def callArgOk (st : List AS) (ty : MirTy) (a : AV) :
    Bool :=
  match a with
  | .own k => ownArgOk st ty k
  | .ownSlice k _ => ownSliceArgOk st ty k
  | a => a.isFree

/-- Types of arguments that can be passed to a callee. -/
@[expose] noncomputable def callTys (st : List AS) :
    List (MirTy × AV) → Option (List MirTy)
  | [] => some []
  | (ty, a) :: as =>
    match callArgOk st ty a with
    | false => none
    | true =>
      match callTys st as with
      | some ts => some (ty :: ts)
      | none => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- A shared reference to a local is valid in the current memory. -/
theorem ownArg_valOk (h : FrameOk W B tys st ls m) {ty : MirTy} {k : LocalId}
    {v : Val} (hv : AVOk W B tys ls ty (.own k) v)
    (hk : ownArgOk st ty k = true) : ValOk m W ty v := by
  exact match hv with
  | ⟨mu, pt, aid, ht, hB, hty, hl, hve⟩ => by
    subst ht
    subst hve
    unfold ownArgOk at hk
    change (match some (mu, pt), Trusted.MirSemantics.getElem? st k with
      | some (.shared, pt), some (.cell _) =>
        match pointeeLeaves pt with
        | some (_, ls) => flatLeaves ls
        | none => false
      | _, _ => false) = true at hk
    cases hst : Trusted.MirSemantics.getElem? st k with
    | none => rw [hst] at hk; cases mu <;> injection hk
    | some s =>
      rw [hst] at hk
      cases mu with
      | «mut» => cases s <;> injection hk
      | shared =>
        cases s with
        | cell a =>
          dsimp only at hk
          cases hpl : pointeeLeaves pt with
          | none => rw [hpl] at hk; injection hk
          | some q =>
            exact match q, hpl, hk with
            | (lay, lv), hpl, hk => by
              rw [hpl] at hk
              exact match h.slot hty hst with
              | ⟨sl, hl', hOk⟩ => by
                exact match cell_pointsTo (W' := W) hpl hk hOk with
                | ⟨aid', hsl, hP⟩ => by
                  rw [hl] at hl'
                  injection hl' with hl'
                  subst hsl
                  injection hl' with hl'
                  injection hl' with hl' _
                  subst hl'
                  exact ValOk.thin (mu := .shared) hP
        | _ => injection hk

/-- A shared slice of a local array is valid in the current memory. -/
theorem ownSliceArg_valOk (h : FrameOk W B tys st ls m) {ty : MirTy}
    {k : LocalId} {n : Nat} {v : Val}
    (hv : AVOk W B tys ls ty (.ownSlice k n) v)
    (hk : ownSliceArgOk st ty k = true) : ValOk m W ty v := by
  exact match hv with
  | ⟨mu, e, aid, ht, hB, hty, hl, hve⟩ => by
    subst ht
    subst hve
    unfold ownSliceArgOk at hk
    cases hs : asSliceRef (.ref mu (.slice e)) with
    | none => rw [hs] at hk; injection hk
    | some q =>
      exact match q, hs with
      | (mu', w, s), hs => by
        have he := asSliceRef_eq hs
        injection he with e1 e2
        injection e2 with e2
        subst e1
        subst e2
        rw [hs] at hk
        cases hst : Trusted.MirSemantics.getElem? st k with
        | none => rw [hst] at hk; cases mu <;> injection hk
        | some sk =>
          rw [hst] at hk
          cases mu with
          | «mut» => cases sk <;> injection hk
          | shared =>
            cases sk with
            | cell a =>
              exact match h.slot hty hst with
              | ⟨sl, hl', hOk⟩ => by
                exact match cell_sliceTo (W' := W) (mu := false)
                    (fun hc => by injection hc) hB hOk with
                | ⟨_, aid', hsl, hS⟩ => by
                  rw [hl] at hl'
                  injection hl' with hl'
                  subst hsl
                  injection hl' with hl'
                  injection hl' with hl' _
                  subst hl'
                  exact .ref ⟨w, s, rfl, hS⟩
            | _ => injection hk

theorem callArg_valOk (h : FrameOk W B tys st ls m) {ty : MirTy} {a : AV}
    {v : Val} (hv : AVOk W B tys ls ty a v) (ha : callArgOk st ty a = true) :
    ValOk m W ty v := by
  cases a with
  | own k => exact ownArg_valOk h hv ha
  | ownSlice k n => exact ownSliceArg_valOk h hv ha
  | _ => exact ValOk.ext h.ext (hv.free ha)

/-- Arguments that `callTys` accepts are valid for the callee. -/
theorem ArgsOk.call (h : FrameOk W B tys st ls m) :
    ∀ {args : List (MirTy × AV)} {vs : List (MirTy × Val)} {ts : List MirTy},
      callTys st args = some ts → ArgsOk W B tys ls args vs →
      ValsOk m W ts (argValues vs) ∧ typedArgsMatchV2 vs ts = true
  | [], [], ts, hf, _ => by
    injection hf with hf
    subst hf
    exact ⟨True.intro, rfl⟩
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | (ty, a) :: as, (ty', v) :: vs, ts, hf, hA => by
    exact match hA with
    | ⟨ht, hAV, hRest⟩ => by
      subst ht
      unfold callTys at hf
      cases h1 : callArgOk st ty' a with
      | false => rw [h1] at hf; injection hf
      | true =>
        rw [h1] at hf
        cases h2 : callTys st as with
        | none => rw [h2] at hf; injection hf
        | some ts' =>
          rw [h2] at hf
          injection hf with hf
          subst hf
          have hR := ArgsOk.call h h2 hRest
          refine ⟨⟨callArg_valOk h hAV h1, hR.1⟩, ?_⟩
          change (MirTy.beq ty' ty' && typedArgsMatchV2 vs ts') = true
          rw [mirTy_beq_refl, hR.2]
          rfl

end

end Anneal.AutoV2
