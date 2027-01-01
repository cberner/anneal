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
public import Anneal.EquivV2.Nums
public import Anneal.EquivV2.Direct.Cells

public section

/-!
# Core operations with and without the locals of one side
(`Anneal.EquivV2.Direct.Core`)

The original has more allocations than the other body. An operation in `okCore`
still gives both the same result, because it fails if it does not find an
allocation. `next` of a range changes the range in the way of `range_step`.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- Core operations that both sides may call with the same arguments. -/
@[expose] def okCore (op : CoreCallOp) : Bool :=
  match op with
  | .vecIndex | .vecIndexMut | .rangeIntoIter
  | .numCountOnes _ _ | .numLeadingZeros _ _ | .numTrailingZeros _ _
  | .numDivCeil _ _ | .numSaturatingSub _ _ | .cmpMin _ _ | .cmpMax _ _ =>
    true
  | _ => false

/-- `m` has all allocations of `m'`. -/
@[expose] def Above (m m' : MemoryState) : Prop :=
  ∀ {a : AllocId} {al : Allocation}, look m' a = some al → look m a = some al

section
variable {m m' m₁ m₁' : MemoryState} {vt : List VTableDesc}
  {args : List (MirTy × Val)} {t d : MirTy} {v v' : Val} {o o' : Option Val}

/-- Two loads from the same place, in different memory. -/
theorem load_agree (hM : Above m m') {pl : MemPlace}
    (h : loadIndirectV2 m t pl = .ok o) (h' : loadIndirectV2 m' t pl = .ok o') :
    o' = o := by
  induction hA : look m' pl.allocId with
  | none =>
    unfold loadIndirectV2 at h'
    induction hL : layoutOfTyV2 t with
    | none => rw [hL] at h'; injection h'
    | some lay =>
      rw [hL] at h'
      dsimp only at h'
      unfold readBytes at h'
      rw [show findAllocation pl.allocId m'.allocations = none from hA] at h'
      injection h'
  | some al =>
    have hE : look m' pl.allocId = look m pl.allocId := hA.trans (hM hA).symm
    have hG := loadIndirect_local (o := pl.offset) hE t
    exact match pl, h, h', hG with
    | ⟨a, n⟩, h, h', hG => by
      rw [show loadIndirectV2 m' t ⟨a, n⟩ = _ from hG, h] at h'
      injection h' with h'
      exact h'.symm

/-- What reading the handle of a `Vec` went through. -/
theorem readVec_inv {b : Bool} {elem : MirTy} {p : PtrVal} {x : VecModel}
    (h : readVecFromRef m b elem p = .ok x) :
    ∃ a bp cap len, p.allocId = some a ∧ x = ⟨elem, bp, cap, len⟩ ∧
      loadIndirectV2 m (.vec elem) ⟨a, p.offsetBytes.toNat⟩ =
        .ok (some (.vec bp cap len)) := by
  unfold readVecFromRef at h
  have h := (ok_check h).2
  dsimp only at h
  induction h1 : refValidInMem m (if b = true then .mut else .shared) (.vec elem)
      (.ptr p) with
  | error e => rw [h1] at h; injection h
  | ok u =>
    rw [h1] at h
    dsimp only at h
    induction ha : p.allocId with
    | none => rw [ha] at h; injection h
    | some a =>
      rw [ha] at h
      dsimp only at h
      induction hL : loadIndirectV2 m (.vec elem) ⟨a, p.offsetBytes.toNat⟩ with
      | error e => rw [hL] at h; injection h
      | ok y =>
        induction y with
        | none => rw [hL] at h; injection h
        | some y =>
          rw [hL] at h
          cases y with
          | vec bp cap len =>
            dsimp only at h
            induction hV : vecRefValidInMem m b ⟨elem, bp, cap, len⟩ with
            | error e => rw [hV] at h; injection h
            | ok u =>
              rw [hV] at h
              injection h with h
              exact ⟨a, bp, cap, len, rfl, h.symm, hL⟩
          | _ => injection h

theorem readVec_agree (hM : Above m m') {b : Bool} {elem : MirTy} {p : PtrVal}
    {x x' : VecModel} (h : readVecFromRef m b elem p = .ok x)
    (h' : readVecFromRef m' b elem p = .ok x') : x' = x := by
  exact match readVec_inv h, readVec_inv h' with
  | ⟨a, bp, cap, len, h1, h2, h3⟩, ⟨a', bp', cap', len', h1', h2', h3'⟩ => by
    rw [h1] at h1'
    injection h1' with h1'
    subst h1'
    have hE := load_agree hM h3 h3'
    injection hE with hE
    injection hE with e1 e2 e3
    rw [h2, h2', e1, e2, e3]

/-- An address in a buffer depends only on the buffer. -/
theorem advance_agree {n i : Nat} {p q q' : PtrVal}
    (h : ptrAdvanceElem m n p i = .ok q)
    (h' : ptrAdvanceElem m' n p i = .ok q') : q' = q := by
  unfold ptrAdvanceElem at h h'
  induction h0 : Nat.beq n 0 with
  | true =>
    rw [h0] at h h'
    injection h with h
    injection h' with h'
    exact h'.symm.trans h
  | false =>
    rw [h0] at h h'
    have h : ptrAddInMem m n p i = .ok q := h
    have h' : ptrAddInMem m' n p i = .ok q' := h'
    unfold ptrAddInMem at h h'
    have h := (ok_check h).2
    have h' := (ok_check h').2
    induction ha : p.allocId with
    | none =>
      rw [ha] at h h'
      have hE := h'.symm.trans h
      injection hE
    | some a =>
      rw [ha] at h h'
      dsimp only at h h'
      induction hA : findAllocation a m.allocations with
      | none => rw [hA] at h; injection h
      | some al =>
        induction hA' : findAllocation a m'.allocations with
        | none => rw [hA'] at h'; injection h'
        | some al' =>
          rw [hA] at h
          rw [hA'] at h'
          have h := (ok_check h).2
          have h' := (ok_check h').2
          injection h with h
          injection h' with h'
          exact h'.symm.trans h

/-- Two outcomes that agree: the same value with unchanged memory, or a
panic. -/
@[expose] def SameOut (m m' : MemoryState) (o o' : CoreCallOutcome) : Prop :=
  (∃ v, o = .ok v m ∧ o' = .ok v m') ∨ (o = .panicked ∧ o' = .panicked)

theorem index_agree (hM : Above m m') {mu : Mutability} {elem : MirTy}
    {p : PtrVal} {i : UInt64}
    (h : ∀ k, evalVecIndexOutcome m mu elem p i ≠ .fault k)
    (h' : ∀ k, evalVecIndexOutcome m' mu elem p i ≠ .fault k) :
    SameOut m m' (evalVecIndexOutcome m mu elem p i)
      (evalVecIndexOutcome m' mu elem p i) := by
  unfold evalVecIndexOutcome
  unfold evalVecIndexOutcome at h h'
  dsimp only
  dsimp only at h h'
  induction h1 : readVecFromRef m (Mutability.beq mu .mut) elem p with
  | error k => rw [h1] at h; exact absurd rfl (h k)
  | ok x =>
    induction h1' : readVecFromRef m' (Mutability.beq mu .mut) elem p with
    | error k => rw [h1'] at h'; exact absurd rfl (h' k)
    | ok x' =>
      have hE := readVec_agree hM h1 h1'
      subst hE
      rw [h1] at h
      rw [h1'] at h'
      induction hL : layoutOfTyV2 elem with
      | none => rw [hL] at h; exact absurd rfl (h _)
      | some lay =>
        rw [hL] at h h'
        dsimp only
        dsimp only at h h'
        induction hB : !Nat.blt i.toNat x'.len.toNat with
        | true => exact .inr ⟨rfl, rfl⟩
        | false =>
          rw [hB] at h h'
          induction h2 : ptrAdvanceElem m lay.size x'.ptr i.toNat with
          | error k => rw [h2] at h; exact absurd rfl (h k)
          | ok q =>
            induction h2' : ptrAdvanceElem m' lay.size x'.ptr i.toNat with
            | error k => rw [h2'] at h'; exact absurd rfl (h' k)
            | ok q' =>
              have hE := advance_agree h2 h2'
              subst hE
              rw [h2] at h
              rw [h2'] at h'
              dsimp only
              dsimp only at h h'
              induction h3 : refValidInMem m mu elem (.ptr q') with
              | error k => rw [h3] at h; exact absurd rfl (h k)
              | ok u =>
                induction h3' : refValidInMem m' mu elem (.ptr q') with
                | error k => rw [h3'] at h'; exact absurd rfl (h' k)
                | ok u' => exact .inl ⟨_, rfl, rfl⟩

/-- This proof fits every call that computes to this outcome, and each use of it
is a single constant. -/
theorem unsupported_eq : CoreCallOutcome.fault .unsupported =
    CoreCallOutcome.fault .unsupported := rfl

/-- These operations on integers fail for other arguments. -/
theorem ints_or_fault {op : CoreCallOp} (hO : okCore op = true) {n : Nat}
    (hA : arity op = n + 1) :
    Ints (n + 1) args ∨
      ∀ m, coreRun vt m op args d = .fault .unsupported := by
  induction op with
  | numCountOnes _ _ | numLeadingZeros _ _ | numTrailingZeros _ _ =>
    cases hA
    cases args with
    | nil => exact .inr fun _ => unsupported_eq
    | cons a as =>
      induction a with
      | mk t v =>
        cases t with
        | int w s =>
          cases v with
          | scalar x =>
            cases as with
            | nil => exact .inl ⟨⟨_, _, _, rfl, rfl⟩, trivial⟩
            | cons b bs => exact .inr fun _ => unsupported_eq
          | _ => exact .inr fun _ => unsupported_eq
        | _ => exact .inr fun _ => unsupported_eq
  | numDivCeil _ _ | numSaturatingSub _ _ | cmpMin _ _ | cmpMax _ _ =>
    cases hA
    cases args with
    | nil => exact .inr fun _ => unsupported_eq
    | cons a as =>
      induction a with
      | mk t v =>
        cases t with
        | int w₁ s₁ =>
          cases v with
          | scalar x =>
            cases as with
            | nil => exact .inr fun _ => unsupported_eq
            | cons b bs =>
              induction b with
              | mk t' v' =>
                cases t' with
                | int w₂ s₂ =>
                  cases v' with
                  | scalar y =>
                    cases bs with
                    | nil =>
                      exact .inl ⟨⟨_, _, _, rfl, rfl⟩, ⟨_, _, _, rfl, rfl⟩,
                        trivial⟩
                    | cons c cs => exact .inr fun _ => unsupported_eq
                  | _ => exact .inr fun _ => unsupported_eq
                | _ => exact .inr fun _ => unsupported_eq
          | _ => exact .inr fun _ => unsupported_eq
        | _ => exact .inr fun _ => unsupported_eq
  | vecIndex | vecIndexMut | rangeIntoIter => injection hA
  | _ => injection hO

/-- An outcome that does not depend on memory is the same on both sides. -/
theorem steady_agree {f : MemoryState → CoreCallOutcome} (hS : Steady f)
    (h : ∀ k, f m ≠ .fault k) : SameOut m m' (f m) (f m') :=
  match hS with
  | .inl ⟨k, hk⟩ => absurd (hk m) (h k)
  | .inr ⟨v, hv⟩ => .inl ⟨v, hv m, hv m'⟩

/-- An outcome after a check of the type of the result. -/
theorem guard_agree {op : CoreCallOp} {b : Bool} {x x' y y' : CoreCallOutcome}
    (e : coreRun vt m op args d =
      (match (if !b then some (CoreCallOutcome.fault .unsupported)
        else some x) with | some res => res | none => y))
    (e' : coreRun vt m' op args d =
      (match (if !b then some (CoreCallOutcome.fault .unsupported)
        else some x') with | some res => res | none => y'))
    (h : ∀ k, coreRun vt m op args d ≠ .fault k)
    (h' : ∀ k, coreRun vt m' op args d ≠ .fault k)
    (hG : (∀ k, x ≠ .fault k) → (∀ k, x' ≠ .fault k) → SameOut m m' x x') :
    SameOut m m' (coreRun vt m op args d) (coreRun vt m' op args d) := by
  induction b with
  | false => exact absurd e (h _)
  | true =>
    have e : coreRun vt m op args d = x := e
    have e' : coreRun vt m' op args d = x' := e'
    rw [e, e']
    exact hG (fun k hk => h k (e.trans hk)) (fun k hk => h' k (e'.trans hk))

/-- The arguments of a shared index operation on a `Vec`. -/
theorem vecIndex_args (h : ∀ k, coreRun vt m .vecIndex args d ≠ .fault k) :
    ∃ mu elem p sv, args = [(.ref mu (.vec elem), .ptr p),
      (.int .isize false, .scalar sv)] := by
  cases args with
  | nil => exact (h _ unsupported_eq).elim
  | cons a as =>
    induction a with
    | mk t v =>
      cases t with
      | ref mu pt =>
        cases pt with
        | vec elem =>
          cases v with
          | ptr p =>
            cases as with
            | nil => exact (h _ unsupported_eq).elim
            | cons b bs =>
              induction b with
              | mk t' v' =>
                cases t' with
                | int w s =>
                  induction w with
                  | isize =>
                    induction s with
                    | true => exact (h _ unsupported_eq).elim
                    | false =>
                      cases v' with
                      | scalar sv =>
                        cases bs with
                        | cons c cs => exact (h _ unsupported_eq).elim
                        | nil => exact ⟨mu, elem, p, sv, rfl⟩
                      | _ => exact (h _ unsupported_eq).elim
                  | _ => exact (h _ unsupported_eq).elim
                | _ => exact (h _ unsupported_eq).elim
          | _ => exact (h _ unsupported_eq).elim
        | _ => exact (h _ unsupported_eq).elim
      | _ => exact (h _ unsupported_eq).elim

/-- The arguments of an index operation through a `&mut Vec`. -/
theorem vecIndexMut_args
    (h : ∀ k, coreRun vt m .vecIndexMut args d ≠ .fault k) :
    ∃ elem p sv, args = [(.ref .mut (.vec elem), .ptr p),
      (.int .isize false, .scalar sv)] := by
  cases args with
  | nil => exact (h _ unsupported_eq).elim
  | cons a as =>
    induction a with
    | mk t v =>
      cases t with
      | ref mu pt =>
        induction mu with
        | shared => exact (h _ unsupported_eq).elim
        | «mut» =>
          cases pt with
          | vec elem =>
            cases v with
            | ptr p =>
              cases as with
              | nil => exact (h _ unsupported_eq).elim
              | cons b bs =>
                induction b with
                | mk t' v' =>
                  cases t' with
                  | int w s =>
                    induction w with
                    | isize =>
                      induction s with
                      | true => exact (h _ unsupported_eq).elim
                      | false =>
                        cases v' with
                        | scalar sv =>
                          cases bs with
                          | cons c cs => exact (h _ unsupported_eq).elim
                          | nil => exact ⟨elem, p, sv, rfl⟩
                        | _ => exact (h _ unsupported_eq).elim
                    | _ => exact (h _ unsupported_eq).elim
                  | _ => exact (h _ unsupported_eq).elim
            | _ => exact (h _ unsupported_eq).elim
          | _ => exact (h _ unsupported_eq).elim
      | _ => exact (h _ unsupported_eq).elim

/-- `into_iter` for a range returns the range. -/
theorem intoIter_agree (h : ∀ k, coreRun vt m .rangeIntoIter args d ≠ .fault k) :
    SameOut m m' (coreRun vt m .rangeIntoIter args d)
      (coreRun vt m' .rangeIntoIter args d) := by
  cases args with
  | nil => exact (h _ unsupported_eq).elim
  | cons a as =>
    induction a with
    | mk t v =>
      cases as with
      | cons b bs => exact (h _ unsupported_eq).elim
      | nil =>
        have hE : ∃ c : Bool, ∀ m, coreRun vt m .rangeIntoIter [(t, v)] d =
            .ofExcept (if c = true then .ok (v, m)
              else .error .unsupported) := ⟨_, fun _ => rfl⟩
        refine steady_agree (f := fun m =>
          coreRun vt m .rangeIntoIter [(t, v)] d) ?_ h
        exact match hE with
        | ⟨false, hE⟩ => .inl ⟨.unsupported, hE⟩
        | ⟨true, hE⟩ => .inr ⟨v, hE⟩

/-- The operations in `okCore`: those on integers and three others. -/
theorem okCore_inv {op : CoreCallOp} (hO : okCore op = true) :
    (∃ n, arity op = n + 1) ∨ op = .rangeIntoIter ∨ op = .vecIndex ∨
      op = .vecIndexMut := by
  induction op with
  | rangeIntoIter => exact .inr (.inl rfl)
  | vecIndex => exact .inr (.inr (.inl rfl))
  | vecIndexMut => exact .inr (.inr (.inr rfl))
  | _ => first | exact .inl ⟨_, rfl⟩ | injection hO

/-- An operation in `okCore` has the same outcome on both sides. -/
theorem core_agree (hM : Above m m') {op : CoreCallOp} (hO : okCore op = true)
    (h : ∀ k, coreRun vt m op args d ≠ .fault k)
    (h' : ∀ k, coreRun vt m' op args d ≠ .fault k) :
    SameOut m m' (coreRun vt m op args d) (coreRun vt m' op args d) := by
  exact match okCore_inv hO with
  | .inl ⟨n, hA⟩ =>
    match ints_or_fault (vt := vt) (d := d) (args := args) hO hA with
    | .inr hF => absurd (hF m) (h _)
    | .inl hI =>
      steady_agree (f := fun m => coreRun vt m op args d)
        (steady_arity hA (hA.symm ▸ hI)) h
  | .inr (.inl hE) => by subst hE; exact intoIter_agree h
  | .inr (.inr (.inl hE)) => by
    subst hE
    exact match vecIndex_args h with
    | ⟨mu, elem, p, sv, hA⟩ => by
      subst hA
      exact guard_agree (b := MirTy.beq d (.ref .shared elem)) rfl rfl h h'
        (index_agree hM)
  | .inr (.inr (.inr hE)) => by
    subst hE
    exact match vecIndexMut_args h with
    | ⟨elem, p, sv, hA⟩ => by
      subst hA
      exact guard_agree (b := MirTy.beq d (.ref .mut elem)) rfl rfl h h'
        (index_agree hM)

/-- `next` for a `Range<usize>`. -/
theorem rangeNext_run (vt : List VTableDesc) (m : MemoryState) (p : PtrVal)
    (d : MirTy) :
    coreRun vt m .rangeNext [(.ref .mut rangeTy, .ptr p)] d =
      .ofExcept (if MirTy.beq d (.option (.int .isize false)) = true then
        execIteratorNext m rangeTy p rangeIteratorNextValue
          (storeRangeProgress m rangeTy) else .error .unsupported) := by
  change CoreCallOutcome.ofExcept
    (if MirTy.beq d (.option (.int .isize false)) = true then _
      else if MirTy.beq d (.option (.int .isize false)) = true then _
        else _) = _
  induction MirTy.beq d (.option (.int .isize false)) <;> rfl

/-- What `next` does with a range in the memory of a local. -/
theorem range_step {a : AllocId} {lo hi : UInt64}
    (hH : Holds m a rangeTy (some (.range lo hi)))
    (hF : ∀ k, coreRun vt m .rangeNext [(.ref .mut rangeTy, refTo a)] d ≠
      .fault k) :
    d = .option (.int .isize false) ∧
      ((Nat.blt lo.toNat hi.toNat = false ∧
        coreRun vt m .rangeNext [(.ref .mut rangeTy, refTo a)] d =
          .ok (.optionVal none) m) ∨
      Nat.blt lo.toNat hi.toNat = true ∧ ∃ m₁,
        coreRun vt m .rangeNext [(.ref .mut rangeTy, refTo a)] d =
          .ok (.optionVal (some (iteratorUsize lo.toNat))) m₁ ∧
        storeRangeProgress m rangeTy ⟨a, 0⟩
          (.range (UInt64.ofNat (lo.toNat + 1)) hi) = .ok m₁) := by
  have hE := rangeNext_run vt m ⟨some a, 0, .isize⟩ d
  induction hB : MirTy.beq d (.option (.int .isize false)) with
  | false => rw [hB] at hE; exact absurd hE (hF _)
  | true =>
    have hd := mirTy_beq_sound _ _ hB
    rw [hB] at hE
    refine ⟨hd, ?_⟩
    have hE : coreRun vt m .rangeNext [(.ref .mut rangeTy, refTo a)] d =
        .ofExcept (execIteratorNext m rangeTy ⟨some a, 0, .isize⟩
          rangeIteratorNextValue (storeRangeProgress m rangeTy)) := hE
    have hBad : ∀ {k : FaultKind}, execIteratorNext m rangeTy
        ⟨some a, 0, .isize⟩ rangeIteratorNextValue
          (storeRangeProgress m rangeTy) = .error k → False := by
      intro k h
      rw [h] at hE
      exact hF k hE
    unfold execIteratorNext at hE hBad
    induction h1 : refValidInMem m .mut rangeTy (.ptr ⟨some a, 0, .isize⟩) with
    | error k => rw [h1] at hBad; exact (hBad rfl).elim
    | ok u =>
      rw [h1, show layoutOfTyV2 rangeTy = some ⟨16, 3⟩ from rfl] at hE hBad
      dsimp only at hE hBad
      have hLoad : loadIndirectV2 m rangeTy ⟨a, (0 : UInt64).toNat⟩ = _ :=
        hH.load
      induction h2 : loadMutSwapEndpointV2 m rangeTy ⟨16, 3⟩
          ⟨some a, 0, .isize⟩ with
      | error k => rw [h2] at hBad; exact (hBad rfl).elim
      | ok q =>
        have hq : q = (some ⟨a, 0⟩, .range lo hi) := by
          unfold loadMutSwapEndpointV2 at h2
          dsimp only at h2
          induction hA : findAllocation a m.allocations with
          | none => rw [hA] at h2; injection h2
          | some al =>
            rw [hA] at h2
            have h2 := (ok_check h2).2
            rw [hLoad] at h2
            injection h2 with h2
            exact h2.symm
        subst hq
        rw [h2] at hE hBad
        dsimp only at hE hBad
        have hStep : rangeIteratorNextValue (.range lo hi) =
            match (if Nat.blt lo.toNat hi.toNat = true then
              some (lo.toNat, lo.toNat + 1, hi.toNat, false) else none :
                Option (Nat × Nat × Nat × Bool)) with
            | none => .ok (.optionVal none, .range lo hi)
            | some (item, x, y, _) =>
              .ok (.optionVal (some (iteratorUsize item)),
                .range (UInt64.ofNat x) (UInt64.ofNat y)) := by
          change rangeNextValue false (.range lo hi) = _
          unfold rangeNextValue rangeIteratorStep
          dsimp only
          induction Nat.blt lo.toNat hi.toNat <;> rfl
        rw [hStep] at hE hBad
        induction hL : Nat.blt lo.toNat hi.toNat with
        | false =>
          rw [hL] at hE
          exact .inl ⟨rfl, hE⟩
        | true =>
          rw [hL] at hE hBad
          have hE : coreRun vt m .rangeNext [(.ref .mut rangeTy, refTo a)] d =
              .ofExcept (match storeRangeProgress m rangeTy ⟨a, 0⟩
                  (.range (UInt64.ofNat (lo.toNat + 1))
                    (UInt64.ofNat hi.toNat)) with
                | .error k => .error k
                | .ok m₁ => .ok (.optionVal (some (iteratorUsize lo.toNat)),
                    m₁)) := hE
          rw [uint64_ofNat_toNat] at hE
          induction hS : storeRangeProgress m rangeTy ⟨a, 0⟩
              (.range (UInt64.ofNat (lo.toNat + 1)) hi) with
          | error k => rw [hS] at hE; exact absurd hE (hF k)
          | ok m₁ =>
            rw [hS] at hE
            exact .inr ⟨rfl, m₁, hE, rfl⟩

end

end Anneal.EquivV2.Direct
