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
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Frame

public section

/-!
# Types without references (`Anneal.AutoV2.NoRef`)

A value of such a type may leave its frame: it is valid in every memory, and
the checks that the semantics runs on returned references have nothing to look
at.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Types whose values contain no reference and own no memory, up to nesting
depth `n`. -/
@[expose] noncomputable def noRefAt : Nat → MirTy → Bool
  | 0, _ => false
  | n + 1, ty =>
    match ty with
    | .bool | .int _ _ | .unit | .char | .ordering => true
    | .array (.int _ _) _ => true
    | .range (.int .isize false) => true
    | .struct_ _ fs => fs.all (noRefAt n)
    | .tuple fs => fs.all (noRefAt n)
    | .option ty => noRefAt n ty
    | _ => false

/-- `noRefAt` for the depth that the checker supports. -/
@[expose] noncomputable def isNoRefTy (ty : MirTy) : Bool := noRefAt tyDepth ty

/-- `isNoRefTy` for each element. -/
@[expose] noncomputable def isNoRefTys (tys : List MirTy) : Bool :=
  tys.all isNoRefTy

/-- What the checks on returned references compute for a value without
references. -/
structure NoRefFacts (m : MemoryState) (ty : MirTy) (v : Val) : Prop where
  dyn : tyHasDynV2 ty = false
  nested : tyHasNestedHeapHandleV2 ty = false
  ids : ptrOrRefAllocIds ty v = []
  refs : refAllocIds ty v = []
  spans : refAccessSpans ty v = []
  valid : refsValidInMem m ty v = true

/-- `NoRefFacts` for lists. -/
structure NoRefFactsList (m : MemoryState) (tys : List MirTy) (vs : List Val) :
    Prop where
  dyn : tyListHasDynV2 tys = false
  nested : tyListHasNestedHeapHandleV2 tys = false
  ids : ptrOrRefAllocIdsList tys vs = []
  refs : refAllocIdsList tys vs = []
  spans : refAccessSpansList tys vs = []
  valid : refsValidInMemList m tys vs = true

theorem NoRefFactsList.cons {m : MemoryState} {ty : MirTy} {tys : List MirTy}
    {v : Val} {vs : List Val} (h1 : NoRefFacts m ty v)
    (h2 : NoRefFactsList m tys vs) :
    NoRefFactsList m (ty :: tys) (v :: vs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (tyHasDynV2 ty || tyListHasDynV2 tys) = false
    rw [h1.dyn, h2.dyn]
    rfl
  · change (tyHasNestedHeapHandleV2 ty ||
      tyListHasNestedHeapHandleV2 tys) = false
    rw [h1.nested, h2.nested]
    rfl
  · change ptrOrRefAllocIds ty v ++ ptrOrRefAllocIdsList tys vs = []
    rw [h1.ids, h2.ids]
    rfl
  · change refAllocIds ty v ++ refAllocIdsList tys vs = []
    rw [h1.refs, h2.refs]
    rfl
  · change refAccessSpans ty v ++ refAccessSpansList tys vs = []
    rw [h1.spans, h2.spans]
    rfl
  · change (refsValidInMem m ty v && refsValidInMemList m tys vs) = true
    rw [h1.valid, h2.valid]
    rfl

theorem intArray_ids (w : IntWidth) (s : Bool) : ∀ vs : List Val,
    ptrOrRefAllocIdsArray (.int w s) vs = [] ∧
      refAllocIdsArray (.int w s) vs = [] ∧
      refAccessSpansArray (.int w s) vs = []
  | [] => ⟨rfl, rfl, rfl⟩
  | v :: vs => by
    have h := intArray_ids w s vs
    refine ⟨?_, ?_, ?_⟩
    · unfold ptrOrRefAllocIdsArray
      rw [h.1]
      cases v <;> rfl
    · unfold refAllocIdsArray
      rw [h.2.1]
      cases v <;> rfl
    · unfold refAccessSpansArray
      rw [h.2.2]
      cases v <;> rfl

/-- A type without references has no trait object and no nested owner. -/
theorem noRefAt_dyn : ∀ {n : Nat} {ty : MirTy}, noRefAt n ty = true →
    tyHasDynV2 ty = false ∧ tyHasNestedHeapHandleV2 ty = false := by
  intro n
  induction n with
  | zero => intro ty h; injection h
  | succ n ih =>
    have hList : ∀ {tys : List MirTy}, tys.all (noRefAt n) = true →
        tyListHasDynV2 tys = false ∧
          tyListHasNestedHeapHandleV2 tys = false := by
      intro tys
      induction tys with
      | nil => exact fun _ => ⟨rfl, rfl⟩
      | cons ty tys ihs =>
        intro ht
        have ht' : (noRefAt n ty && tys.all (noRefAt n)) = true := ht
        have h1 := ih (bool_and_left ht')
        have h2 := ihs (bool_and_right ht')
        refine ⟨?_, ?_⟩
        · change (tyHasDynV2 ty || tyListHasDynV2 tys) = false
          rw [h1.1, h2.1]
          rfl
        · change (tyHasNestedHeapHandleV2 ty ||
            tyListHasNestedHeapHandleV2 tys) = false
          rw [h1.2, h2.2]
          rfl
    intro ty ht
    cases ty with
    | bool | int _ _ | unit | char | ordering => exact ⟨rfl, rfl⟩
    | array e k =>
      cases e with
      | int w s => exact ⟨rfl, rfl⟩
      | _ => injection ht
    | range e =>
      cases e with
      | int w s => exact ⟨rfl, rfl⟩
      | _ => injection ht
    | struct_ l fs => exact hList (tys := fs) ht
    | tuple fs => exact hList (tys := fs) ht
    | option ty => exact ih (ty := ty) ht
    | _ => injection ht

theorem ValOk.noRefAt {m : MemoryState} {W : WriteSet} (m' : MemoryState) :
    ∀ {n : Nat} {ty : MirTy} {v : Val}, noRefAt n ty = true → ValOk m W ty v →
      NoRefFacts m' ty v := by
  intro n
  induction n with
  | zero => intro ty v h _; injection h
  | succ n ih =>
    have hList : ∀ {tys : List MirTy} {vs : List Val},
        tys.all (Anneal.AutoV2.noRefAt n) = true → ValsOk m W tys vs →
          NoRefFactsList m' tys vs := by
      intro tys
      induction tys with
      | nil =>
        intro vs _ h
        cases vs with
        | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | cons v vs => exact absurd h id
      | cons ty tys ihs =>
        intro vs ht h
        cases vs with
        | nil => exact absurd h id
        | cons v vs =>
          have ht' : (Anneal.AutoV2.noRefAt n ty &&
            tys.all (Anneal.AutoV2.noRefAt n)) = true := ht
          exact .cons (ih (bool_and_left ht') h.1)
            (ihs (bool_and_right ht') h.2)
    intro ty v ht h
    cases ty with
    | bool | int _ _ | unit | char | ordering =>
      cases v <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | array e k =>
      cases e with
      | int w s =>
        exact match array_val_inv (h.leaf rfl).2 with
        | ⟨vs, hv⟩ => by
          subst hv
          have hi := intArray_ids w s vs
          exact ⟨rfl, rfl, hi.1, hi.2.1, hi.2.2, refsValidArray_int m' w s vs⟩
      | _ => injection ht
    | range e =>
      cases e with
      | int w s => cases v <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | _ => injection ht
    | struct_ l fs =>
      exact match h.struct_inv with
      | ⟨vs, hv, hs⟩ => by
        subst hv
        have hF := hList ht hs
        exact ⟨hF.dyn, hF.nested, hF.ids, hF.refs, hF.spans, hF.valid⟩
    | tuple fs =>
      exact match h.tuple_inv with
      | ⟨vs, hv, hs⟩ => by
        subst hv
        have hF := hList ht hs
        exact ⟨hF.dyn, hF.nested, hF.ids, hF.refs, hF.spans, hF.valid⟩
    | option ty =>
      have ht' : Anneal.AutoV2.noRefAt n ty = true := ht
      exact match h.option_inv with
      | .inl hv => by
        subst hv
        have hD := noRefAt_dyn ht'
        exact ⟨hD.1, hD.2, rfl, rfl, rfl, rfl⟩
      | .inr ⟨x, hv, hx⟩ => by
        subst hv
        have hF := ih ht' hx
        exact ⟨hF.dyn, hF.nested, hF.ids, hF.refs, hF.spans, hF.valid⟩
    | _ => injection ht

/-- A valid value without references has `NoRefFacts` in every memory. -/
theorem ValOk.noRef {m : MemoryState} {W : WriteSet} (m' : MemoryState)
    {ty : MirTy} {v : Val} (ht : isNoRefTy ty = true) (h : ValOk m W ty v) :
    NoRefFacts m' ty v :=
  h.noRefAt m' ht

/-- `ValOk.noRef` for lists. -/
theorem ValsOk.noRefs {m : MemoryState} {W : WriteSet} (m' : MemoryState) :
    ∀ {tys : List MirTy} {vs : List Val}, isNoRefTys tys = true →
      ValsOk m W tys vs → NoRefFactsList m' tys vs
  | [], [], _, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | [], _ :: _, _, h => absurd h id
  | _ :: _, [], _, h => absurd h id
  | ty :: tys, v :: vs, ht, h => by
    have ht' : (isNoRefTy ty && isNoRefTys tys) = true := ht
    exact .cons (ValOk.noRef m' (bool_and_left ht') h.1)
      (ValsOk.noRefs m' (tys := tys) (vs := vs) (bool_and_right ht') h.2)

theorem noRef_dyn {ty : MirTy} (h : isNoRefTy ty = true) :
    tyHasDynV2 ty = false ∧ tyHasNestedHeapHandleV2 ty = false :=
  noRefAt_dyn h

theorem ValOk.moveAt {m m' : MemoryState} {W W' : WriteSet} : ∀ {n : Nat}
    {ty : MirTy} {v : Val}, Anneal.AutoV2.noRefAt n ty = true →
      ValOk m W ty v → ValOk m' W' ty v := by
  intro n
  induction n with
  | zero => intro ty v h _; injection h
  | succ n ih =>
    have hList : ∀ {tys : List MirTy} {vs : List Val},
        tys.all (Anneal.AutoV2.noRefAt n) = true → ValsOk m W tys vs →
          ValsOk m' W' tys vs := by
      intro tys
      induction tys with
      | nil =>
        intro vs _ h
        cases vs with
        | nil => exact trivial
        | cons v vs => exact absurd h id
      | cons ty tys ihs =>
        intro vs ht h
        cases vs with
        | nil => exact absurd h id
        | cons v vs =>
          have ht' : (Anneal.AutoV2.noRefAt n ty &&
            tys.all (Anneal.AutoV2.noRefAt n)) = true := ht
          exact ⟨ih (bool_and_left ht') h.1, ihs (bool_and_right ht') h.2⟩
    intro ty v ht h
    cases ty with
    | bool | int _ _ | unit | char | ordering | array _ _ | range _ =>
      exact .plain (h.leaf rfl).1 (h.leaf rfl).2
    | struct_ l fs =>
      exact match h.struct_inv with
      | ⟨vs, hv, hs⟩ => by subst hv; exact .struct_ (hList ht hs)
    | tuple fs =>
      exact match h.tuple_inv with
      | ⟨vs, hv, hs⟩ => by subst hv; exact .tuple (hList ht hs)
    | option ty =>
      exact match h.option_inv with
      | .inl hv => by subst hv; exact .ofNone
      | .inr ⟨x, hv, hx⟩ => by
        subst hv
        exact .ofSome (ih (ty := ty) ht hx)
    | _ => injection ht

/-- A value without references is valid in every memory. -/
theorem ValOk.move {m m' : MemoryState} {W W' : WriteSet} {ty : MirTy} {v : Val}
    (ht : isNoRefTy ty = true) (h : ValOk m W ty v) : ValOk m' W' ty v :=
  h.moveAt ht

/-- The checks on a returned value pass when it contains no reference. -/
theorem NoRefFacts.escape {m : MemoryState} {ty : MirTy} {v : Val}
    (h : NoRefFacts m ty v) (cm : CallerMemory) :
    hasEscapingRodataPtr cm m ty v = false ∧
      refsStayInCallerMem cm ty v = true ∧
      valueAccessSpans m ty v = [] := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hasEscapingRodataPtr
    rw [h.ids]
    rfl
  · unfold refsStayInCallerMem
    rw [h.refs]
    rfl
  · unfold valueAccessSpans
    rw [h.nested]
    exact h.spans

end Anneal.AutoV2
