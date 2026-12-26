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
public import Anneal.AutoV2.Cell
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.NoRef

public section

/-!
# Arguments of an entry point (`Anneal.AutoV2.EntryArgs`)

The caller of an entry point provides arguments that satisfy
`ValidEntryArgsV2`. This module turns that into `ValsOk`, which is what a frame
relies on, and picks the set of positions that the execution may write:

* any position of caller memory, if no parameter reaches a `Vec`;
* none, if there is no `&mut` parameter;
* what the parameter owns, if a single `&mut` parameter reaches a `Vec` and no
  other parameter does.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A parameter type that the checker supports. `mu` and `vec` say whether a
`&mut` and a `Vec` are allowed. -/
@[expose] noncomputable def paramOk (mu vec : Bool) (ty : MirTy) : Bool :=
  match asRef ty with
  | some (rm, pt) =>
    (mu || Mutability.beq rm .shared) &&
      ((asIntSlice pt).isSome ||
        match pointeeLeaves pt with
        | some (_, ls) => vec || flatLeaves ls
        | none => false)
  | none => isNoRefTy ty

/-- What the write set must provide for parameters that `paramOk mu vec`
accepts. -/
structure WriteOk (B : MemoryState) (W : WriteSet) (mu vec : Bool) : Prop where
  write : mu = true → ∀ aid a i, look B aid = some a → W aid i
  keep : vec = true → ∀ aid i, ¬ W aid i

theorem valOk_of_noRefAt (m : MemoryState) (W : WriteSet) : ∀ {n : Nat}
    {ty : MirTy} {v : Val}, noRefAt n ty = true → checkValV2 v ty = true →
      ValOk m W ty v := by
  intro n
  induction n with
  | zero => intro ty v h _; injection h
  | succ n ih =>
    have hList : ∀ {tys : List MirTy} {vs : List Val},
        tys.all (noRefAt n) = true → checkValV2List vs tys = true →
          ValsOk m W tys vs := by
      intro tys
      induction tys with
      | nil =>
        intro vs _ h
        cases vs with
        | nil => exact trivial
        | cons v vs => injection h
      | cons ty tys ihs =>
        intro vs ht h
        cases vs with
        | nil => injection h
        | cons v vs =>
          have ht' : (noRefAt n ty && tys.all (noRefAt n)) = true := ht
          exact ⟨ih (bool_and_left ht') (bool_and_left h),
            ihs (bool_and_right ht') (bool_and_right h)⟩
    intro ty v ht h
    cases ty with
    | bool | int _ _ | unit | char | ordering => exact .plain rfl h
    | array e k =>
      cases e with
      | int w s => exact .plain rfl h
      | _ => injection ht
    | range e =>
      cases e with
      | int w s =>
        cases w with
        | isize =>
          cases s with
          | false => exact .plain rfl h
          | true => injection ht
        | _ => injection ht
      | _ => injection ht
    | struct_ l fs =>
      exact match tuple_val_inv h with
      | ⟨vs, hv, hc⟩ => by subst hv; exact .struct_ (hList ht hc)
    | tuple fs =>
      cases v with
      | tuple vs => exact .tuple (hList (tys := fs) (vs := vs) ht h)
      | boxPtr p l => cases l <;> injection h
      | optionVal o => cases o <;> injection h
      | _ => injection h
    | option ty =>
      cases v with
      | optionVal o =>
        cases o with
        | none => exact .ofNone
        | some v => exact .ofSome (ih (ty := ty) (v := v) ht h)
      | boxPtr p l => cases l <;> injection h
      | _ => injection h
    | _ => injection ht

/-- A well-typed value without references is valid. -/
theorem valOk_of_noRef (m : MemoryState) (W : WriteSet) {ty : MirTy} {v : Val}
    (ht : isNoRefTy ty = true) (h : checkValV2 v ty = true) : ValOk m W ty v :=
  valOk_of_noRefAt m W ht h

/-- `valOk_of_noRef` for lists. -/
theorem valsOk_of_noRefs (m : MemoryState) (W : WriteSet) :
    ∀ {tys : List MirTy} {vs : List Val}, isNoRefTys tys = true →
      checkValV2List vs tys = true → ValsOk m W tys vs
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => by injection h
  | _ :: _, [], _, h => by injection h
  | ty :: tys, v :: vs, ht, h => by
    have ht' : (isNoRefTy ty && isNoRefTys tys) = true := ht
    exact ⟨valOk_of_noRef m W (bool_and_left ht') (bool_and_left h),
      valsOk_of_noRefs m W (tys := tys) (vs := vs) (bool_and_right ht')
        (bool_and_right h)⟩

/-- The reference check of a value of reference type. -/
theorem refValid_of_refsValid {m : MemoryState} {mu : Mutability} {pt : MirTy}
    {v : Val} (h : refsValidInMem m (.ref mu pt) v = true) :
    refValidInMem m mu pt v = .ok () := by
  rw [refsValid_ref] at h
  cases h1 : refValidInMem m mu pt v with
  | ok u => rfl
  | error k => rw [h1] at h; injection h

/-- A well-typed thin reference. -/
theorem thin_val_inv {v : Val} {mu : Mutability} {pt : MirTy}
    {q : LayoutData × List (Nat × Leaf)} (hp : pointeeLeaves pt = some q)
    (h : checkValV2 v (.ref mu pt) = true) :
    ∃ p, v = .ptr p ∧ p.width = .isize := by
  cases v with
  | ptr p =>
    have h' : (!(MirTy.beq pt .fmtFormatter && Mutability.beq mu .shared) &&
      !isUnsizedTy pt && IntWidth.beq p.width .isize) = true := h
    exact ⟨p, rfl, intWidth_eq_of_beq (bool_and_right h')⟩
  | slicePtr p len =>
    exact absurd h (pointee_ind (P := fun ty => ¬ checkValV2 (.slicePtr p len)
      (.ref mu ty) = true) hp (fun _ _ h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by injection h))
  | dynPtr p i =>
    exact absurd h (pointee_ind (P := fun ty => ¬ checkValV2 (.dynPtr p i)
      (.ref mu ty) = true) hp (fun _ _ h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by injection h))
  | boxPtr p l => cases l <;> injection h
  | optionVal o => cases o <;> injection h
  | _ => injection h

/-- Every position of the memory that a slice covers may be written. -/
theorem SliceTo.widen {m : MemoryState} {W W' : WriteSet} {mu : Bool}
    {w : IntWidth} {p : PtrVal} {len : UInt64}
    (hw : mu = true → ∀ aid a i, look m aid = some a → W' aid i)
    (h : SliceTo m W mu w p len) : SliceTo m W' mu w p len := by
  exact match h with
  | ⟨h1, h2, hor⟩ => by
    refine ⟨h1, h2, ?_⟩
    induction hor with
    | inl hz => exact .inl hz
    | inr hn =>
      exact match hn with
      | ⟨aid, a, ha, hl, h3, h4, h5, h6, h7, _⟩ => by
        exact .inr ⟨aid, a, ha, hl, h3, h4, h5, h6, h7,
          fun hmu i _ => hw hmu aid a _ hl⟩

theorem mut_of_paramOk {mu : Bool} {rm : Mutability}
    (h : (mu || Mutability.beq rm .shared) = true)
    (hr : Mutability.beq rm .mut = true) : mu = true := by
  cases mu with
  | true => rfl
  | false =>
    cases rm with
    | shared => injection hr
    | «mut» => injection h

/-- A valid argument of a supported parameter type. -/
theorem param_valOk {B : MemoryState} {W : WriteSet} {mu vec : Bool}
    (hW : WriteOk B W mu vec) {ty : MirTy} {v : Val}
    (hp : paramOk mu vec ty = true) (hc : checkValV2 v ty = true)
    (hr : refsValidInMem B ty v = true) : ValOk B W ty v := by
  unfold paramOk at hp
  cases ht : asRef ty with
  | none =>
    rw [ht] at hp
    exact valOk_of_noRef B W hp hc
  | some q =>
    exact match q, ht with
    | (rm, pt), ht => by
      rw [ht] at hp
      have hT := asRef_eq ht
      subst hT
      have hMut := bool_and_left hp
      have hShape := bool_and_right hp
      have hV := refValid_of_refsValid hr
      cases hs : asIntSlice pt with
      | some z =>
        exact match z, hs with
        | (w, s), hs => by
          have hT := asIntSlice_eq hs
          subst hT
          exact match slice_val_inv hc with
          | ⟨o, a, len, hv⟩ => by
            subst hv
            have h1 : SliceTo B (fun _ _ => True) (Mutability.beq rm .mut) w
                ⟨a, o, .isize⟩ len :=
              sliceTo_of_refValid rfl hV (fun _ _ _ _ _ => True.intro)
            exact .ref ⟨w, s, rfl,
              h1.widen (fun hmu => hW.write (mut_of_paramOk hMut hmu))⟩
      | none =>
        rw [hs] at hShape
        cases hpl : pointeeLeaves pt with
        | none => rw [hpl] at hShape; injection hShape
        | some z =>
          exact match thin_val_inv hpl hc with
          | ⟨p, hv, hw⟩ => by
            subst hv
            exact match z, hpl, hShape with
            | (lay, ls), hpl, hShape => by
              rw [hpl] at hShape
              have hShape' : (vec || flatLeaves ls) = true := hShape
              exact match pointsTo_of_refValid (W := W) hpl hV (by
                  intro aid a _ _ ha hWalk q hq
                  cases hvec : vec with
                  | false =>
                    rw [hvec] at hShape'
                    exact match flat_mem hShape' hq with
                    | ⟨d, n, al, hqe⟩ => by
                      subst hqe
                      intro hmu i _
                      exact hW.write (mut_of_paramOk hMut hmu) aid a _ ha
                  | true =>
                    exact match q, hq with
                    | (d, .ints n al), _ => by
                      intro hmu i _
                      exact hW.write (mut_of_paramOk hMut hmu) aid a _ ha
                    | (d, .vec w s), _ => by
                      refine ⟨fun i _ => hW.keep hvec aid _, fun hmu => ?_⟩
                      exact absurd
                        (hW.write (mut_of_paramOk hMut hmu) aid a 0 ha)
                        (hW.keep hvec aid 0)
                    | (d, .other ty n al), hq => by
                      exact match bufWalk_frozen hWalk hq with
                      | ⟨u, r0, h1, h2, _⟩ => by
                        exact ⟨fun i _ => hW.keep hvec aid _, u, r0, h1, h2,
                          fun b _ i => hW.keep hvec b i⟩) with
              | ⟨aid, hId, hP⟩ => by
                exact match p, hw, hId, hP with
                | ⟨_, o, _⟩, hw, hId, hP => by
                  dsimp only at hw hId hP
                  subst hw
                  subst hId
                  exact .ref ⟨rfl, aid, rfl, hP⟩

/-- Valid arguments of supported parameter types. -/
theorem params_valOk {B : MemoryState} {W : WriteSet} {mu vec : Bool}
    (hW : WriteOk B W mu vec) : ∀ {tys : List MirTy} {vs : List Val},
      tys.all (paramOk mu vec) = true → checkArgsMatchV2 vs tys = true →
      refsValidInMemList B tys vs = true → ValsOk B W tys vs
  | [], [], _, _, _ => True.intro
  | [], _ :: _, _, h, _ => by injection h
  | _ :: _, [], _, h, _ => by injection h
  | ty :: tys, v :: vs, hp, hc, hr =>
    ⟨param_valOk hW (bool_and_left hp) (bool_and_left hc) (bool_and_left hr),
      params_valOk hW (tys := tys) (vs := vs) (bool_and_right hp)
        (bool_and_right hc) (bool_and_right hr)⟩

/-! ## Caller memory -/

theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ (if a ≤ b then b else a)
  cases Nat.decLe a b with
  | isTrue h => rw [ite_eq_left h]; exact h
  | isFalse h => rw [ite_eq_right h]; exact Nat.le_refl a

theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ (if a ≤ b then b else a)
  cases Nat.decLe a b with
  | isTrue h => rw [ite_eq_left h]; exact Nat.le_refl b
  | isFalse h => rw [ite_eq_right h]; exact Nat.le_of_not_le h

theorem natNotElem_find {seen : List AllocId} : ∀ {allocs : List Allocation}
    {aid : AllocId} {a : Allocation}, allocIdsValid seen allocs = true →
      findAllocation aid allocs = some a →
      a.bytes.length < isizeMaxBytes ∧ aid ≤ maxAllocId allocs
  | [], _, _, _, h => by injection h
  | x :: xs, aid, a, hv, h => by
    have h3 := bool_and_left (bool_and_left hv)
    have hLen := bool_and_right h3
    change (if Nat.beq x.allocId aid then some x
      else findAllocation aid xs) = some a at h
    cases hb : Nat.beq x.allocId aid with
    | true =>
      rw [hb] at h
      injection h with h
      subst h
      refine ⟨(nat_blt_iff _ _).mp hLen, ?_⟩
      rw [← nat_eq_of_beq hb]
      exact nat_le_max_left _ _
    | false =>
      rw [hb] at h
      have ih := natNotElem_find (allocs := xs) (bool_and_right hv) h
      exact ⟨ih.1, Nat.le_trans ih.2 (nat_le_max_right _ _)⟩

/-- Parameters without raw pointers start in the memory of the caller. -/
theorem entryMemory_eq {cm : CallerMemory} {tys : List MirTy}
    {args : List Val} (h : tyListHasRawPtrV2 tys = false) :
    entryMemoryForArgsV2 cm tys args = entryMemoryWithCaller cm := by
  unfold entryMemoryForArgsV2
  dsimp only
  rw [h]
  rfl

/-- The memory of an execution starts well formed. -/
theorem entryMemory_wf {cm : CallerMemory}
    (h : validCallerMemory cm = true) : MemWf (entryMemoryWithCaller cm) := by
  intro aid a ha
  have hF := natNotElem_find h ha
  refine ⟨?_, hF.1⟩
  change aid < Nat.max entryMemory.nextAllocId
    (maxAllocAndProvId cm.allocations + 1)
  refine Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ?_) (nat_le_max_right _ _)
  exact Nat.le_trans hF.2 (nat_le_max_left _ _)

end Anneal.AutoV2
