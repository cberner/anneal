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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.CoreScalar

public section

/-!
# Core operations that only read memory (`Anneal.EquivV2.Reads`)

`coreRun` is the result of a core operation. If `readsOnly` holds, then the
operation leaves memory unchanged, so one body may call it without the other.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A core operation, which may use the vtables of the program. -/
@[expose] noncomputable def coreRun (vt : List VTableDesc) (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (d : MirTy) :
    CoreCallOutcome :=
  match op with
  | .memSizeOfVal _ | .memAlignOfVal _
  | .optionUnwrap _ | .tryBranchOption _ =>
    execCoreCallOpWithVTablesOutcome vt m op args d
  | _ => execCoreCallOpWithMemOutcome m op args d

/-- Core operations that do not look at the calling body. -/
@[expose] def bodyFree : CoreCallOp → Bool
  | .ptrReadUnaligned _ _ | .neonLd1 _ => false
  | _ => true

theorem coreExec_run {body : Body} {op : CoreCallOp} (h : bodyFree op = true)
    (m : MemoryState) (args : List (MirTy × Val)) (d : MirTy) :
    AutoV2.coreExec body m op args d = coreRun body.vtables m op args d := by
  induction op <;> first | rfl | injection h

/-- An outcome that leaves the memory `m` unchanged if it has a result. -/
@[expose] def Keeps (m : MemoryState) (o : CoreCallOutcome) : Prop :=
  ∀ (v : Val) (m' : MemoryState), o = .ok v m' → m' = m

section
variable {vt : List VTableDesc} {m : MemoryState} {args : List (MirTy × Val)}
  {d : MirTy}

theorem Keeps.fault {k : FaultKind} : Keeps m (.fault k) :=
  fun _ _ h => by injection h

theorem Keeps.panicked : Keeps m .panicked := fun _ _ h => by injection h

theorem Keeps.ok {v : Val} : Keeps m (.ok v m) := fun _ _ h => by
  injection h with _ h
  exact h.symm

/-- A check of the result type before an operation. -/
theorem Keeps.guard {b : Bool} {x y : CoreCallOutcome} (h : Keeps m x) :
    Keeps m (match (if !b then
        some (CoreCallOutcome.fault .unsupported) else some x) with
      | some res => res
      | none => y) := by
  induction b with
  | true => exact h
  | false => exact .fault

/-- An outcome without a panic that leaves the memory `m` unchanged. -/
@[expose] def Calm (m : MemoryState) (o : CoreCallOutcome) : Prop :=
  (∃ k, o = .fault k) ∨ ∃ v, o = .ok v m

theorem Calm.keeps {o : CoreCallOutcome} (h : Calm m o) : Keeps m o :=
  match h with
  | .inl ⟨_, h⟩ => by rw [h]; exact .fault
  | .inr ⟨_, h⟩ => by rw [h]; exact .ok

theorem Calm.noPanic {o : CoreCallOutcome} (h : Calm m o) : o ≠ .panicked :=
  match h with
  | .inl ⟨_, h⟩ => fun hc => by rw [h] at hc; injection hc
  | .inr ⟨_, h⟩ => fun hc => by rw [h] at hc; injection hc

/-- `Keeps.guard` for an operation that computes a value from memory. -/
theorem Calm.guard {b : Bool} {r : Except FaultKind Val}
    {y : CoreCallOutcome} :
    Calm m (match (match (if !b then
          some (Except.error FaultKind.unsupported)
        else some (match r with
          | .error k => .error k
          | .ok v => .ok (v, m))) with
        | some res => some (CoreCallOutcome.ofExcept res)
        | none => none) with
      | some res => res
      | none => y) := by
  induction b with
  | false => exact .inl ⟨_, rfl⟩
  | true =>
    induction r with
    | error k => exact .inl ⟨_, rfl⟩
    | ok v => exact .inr ⟨_, rfl⟩

/-- An operation that computes a value from memory. -/
theorem Calm.value {op : CoreCallOp} {r : Except FaultKind Val}
    (h : coreRun vt m op args d =
      match r with
      | .ok v => .ok v m
      | .error k => .fault k) : Calm m (coreRun vt m op args d) := by
  rw [h]
  induction r with
  | ok v => exact .inr ⟨_, rfl⟩
  | error k => exact .inl ⟨_, rfl⟩

theorem keeps_index {reqMut : Mutability} {elem : MirTy} {p : PtrVal}
    {i : UInt64} : Keeps m (evalVecIndexOutcome m reqMut elem p i) := by
  unfold evalVecIndexOutcome
  dsimp only
  induction readVecFromRef m (Mutability.beq reqMut .mut) elem p with
  | error k => exact .fault
  | ok v =>
    induction layoutOfTyV2 elem with
    | none => exact .fault
    | some lay =>
      dsimp only
      induction !Nat.blt i.toNat v.len.toNat with
      | true => exact .panicked
      | false =>
        induction ptrAdvanceElem m lay.size v.ptr i.toNat with
        | error k => exact .fault
        | ok q =>
          dsimp only
          induction refValidInMem m reqMut elem (.ptr q) with
          | error k => exact .fault
          | ok u => exact .ok

theorem keeps_vecIndex : Keeps m (coreRun vt m .vecIndex args d) := by
  have hNo : coreRun vt m .vecIndex args d = .fault .unsupported →
      Keeps m (coreRun vt m .vecIndex args d) := fun h => by
    rw [h]
    exact .fault
  cases args with
  | nil => exact hNo rfl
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
        | nil => exact hNo rfl
        | cons b bs =>
        induction b with
        | mk t' v' =>
        cases t' with
        | int w s =>
          induction w with
          | isize =>
            induction s with
            | true => exact hNo rfl
            | false =>
              cases v' with
              | scalar sv =>
                cases bs with
                | cons c cs => exact hNo rfl
                | nil =>
                  exact .guard (b := MirTy.beq d (.ref .shared elem))
                    keeps_index
              | _ => exact hNo rfl
          | _ => exact hNo rfl
        | _ => exact hNo rfl
      | _ => exact hNo rfl
    | _ => exact hNo rfl
  | _ => exact hNo rfl

theorem keeps_vecIndexMut : Keeps m (coreRun vt m .vecIndexMut args d) := by
  have hNo : coreRun vt m .vecIndexMut args d = .fault .unsupported →
      Keeps m (coreRun vt m .vecIndexMut args d) := fun h => by
    rw [h]
    exact .fault
  cases args with
  | nil => exact hNo rfl
  | cons a as =>
  induction a with
  | mk t v =>
  cases t with
  | ref mu pt =>
    induction mu with
    | shared => exact hNo rfl
    | «mut» =>
    cases pt with
    | vec elem =>
      cases v with
      | ptr p =>
        cases as with
        | nil => exact hNo rfl
        | cons b bs =>
        induction b with
        | mk t' v' =>
        cases t' with
        | int w s =>
          induction w with
          | isize =>
            induction s with
            | true => exact hNo rfl
            | false =>
              cases v' with
              | scalar sv =>
                cases bs with
                | cons c cs => exact hNo rfl
                | nil =>
                  exact .guard (b := MirTy.beq d (.ref .mut elem)) keeps_index
              | _ => exact hNo rfl
          | _ => exact hNo rfl
        | _ => exact hNo rfl
      | _ => exact hNo rfl
    | _ => exact hNo rfl
  | _ => exact hNo rfl

theorem calm_vecLen : Calm m (coreRun vt m .vecLen args d) := by
  have hNo : coreRun vt m .vecLen args d = .fault .unsupported →
      Calm m (coreRun vt m .vecLen args d) := fun h => .inl ⟨_, h⟩
  cases args with
  | nil => exact hNo rfl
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
        | cons b bs => exact hNo rfl
        | nil =>
          exact .guard (b := MirTy.beq d (.int .isize false))
            (r := evalVecLen m elem p)
      | _ => exact hNo rfl
    | _ => exact hNo rfl
  | _ => exact hNo rfl

theorem calm_vecDeref : Calm m (coreRun vt m .vecDeref args d) := by
  have hNo : coreRun vt m .vecDeref args d = .fault .unsupported →
      Calm m (coreRun vt m .vecDeref args d) := fun h => .inl ⟨_, h⟩
  cases args with
  | nil => exact hNo rfl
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
        | cons b bs => exact hNo rfl
        | nil =>
          exact .guard (b := MirTy.beq d (.ref .shared (.slice elem)))
            (r := evalVecDeref m .shared elem p)
      | _ => exact hNo rfl
    | _ => exact hNo rfl
  | _ => exact hNo rfl

theorem calm_vecDerefMut : Calm m (coreRun vt m .vecDerefMut args d) := by
  have hNo : coreRun vt m .vecDerefMut args d = .fault .unsupported →
      Calm m (coreRun vt m .vecDerefMut args d) := fun h => .inl ⟨_, h⟩
  cases args with
  | nil => exact hNo rfl
  | cons a as =>
  induction a with
  | mk t v =>
  cases t with
  | ref mu pt =>
    induction mu with
    | shared => exact hNo rfl
    | «mut» =>
    cases pt with
    | vec elem =>
      cases v with
      | ptr p =>
        cases as with
        | cons b bs => exact hNo rfl
        | nil =>
          exact .guard (b := MirTy.beq d (.ref .mut (.slice elem)))
            (r := evalVecDeref m .mut elem p)
      | _ => exact hNo rfl
    | _ => exact hNo rfl
  | _ => exact hNo rfl

/-- Core operations that return their only argument. -/
@[expose] def isId : CoreCallOp → Bool
  | .sliceIntoIter | .rangeIntoIter => true
  | _ => false

/-- What an operation does that returns its argument if two checks pass. -/
theorem id_outcome {a b : Bool} {k k' : FaultKind} {v : Val} :
    Calm m (if a then .fault k else if b then .fault k' else .ok v m) ∧
      ∀ {w : Val} {m' : MemoryState},
        (if a then CoreCallOutcome.fault k
          else if b then .fault k' else .ok v m) = .ok w m' → w = v := by
  induction a with
  | true => exact ⟨.inl ⟨_, rfl⟩, fun h => (by injection h)⟩
  | false =>
    induction b with
    | true => exact ⟨.inl ⟨_, rfl⟩, fun h => (by injection h)⟩
    | false =>
      exact ⟨.inr ⟨_, rfl⟩, fun h => (by injection h with h _; exact h.symm)⟩

theorem isId_ok {op : CoreCallOp} (h : isId op = true) :
    Calm m (coreRun vt m op args d) ∧ ∀ {t : MirTy} {v w : Val}
      {m' : MemoryState}, args = [(t, v)] →
        coreRun vt m op args d = .ok w m' → w = v := by
  induction op with
  | sliceIntoIter =>
    exact match args with
    | [] => ⟨.inl ⟨_, rfl⟩, fun h => (by injection h)⟩
    | _ :: _ :: _ => ⟨.inl ⟨_, rfl⟩, fun h => (by cases h)⟩
    | [(t, v)] => by
      have hR : ∃ (a b : Bool) (k k' : FaultKind),
          coreRun vt m .sliceIntoIter [(t, v)] d =
            (if a then .fault k else if b then .fault k' else .ok v m) :=
        ⟨_, _, _, _, rfl⟩
      exact match hR with
      | ⟨_, _, _, _, hR⟩ => by
        rw [hR]
        refine ⟨id_outcome.1, fun he hO => ?_⟩
        injection he with he
        injection he with _ he
        subst he
        exact id_outcome.2 hO
  | rangeIntoIter =>
    exact match args with
    | [] => ⟨.inl ⟨_, rfl⟩, fun h => (by injection h)⟩
    | _ :: _ :: _ => ⟨.inl ⟨_, rfl⟩, fun h => (by cases h)⟩
    | [(t, v)] => by
      have hR : ∃ c : Bool, coreRun vt m .rangeIntoIter [(t, v)] d =
          CoreCallOutcome.ofExcept
            (if c then .ok (v, m) else .error .unsupported) := ⟨_, rfl⟩
      exact match hR with
      | ⟨false, hR⟩ => by
        rw [hR]
        exact ⟨.inl ⟨_, rfl⟩, fun _ h => (by injection h)⟩
      | ⟨true, hR⟩ => by
        rw [hR]
        refine ⟨.inr ⟨_, rfl⟩, fun he hO => ?_⟩
        injection he with he
        injection he with _ he
        subst he
        injection hO with hO _
        exact hO.symm
  | _ => injection h

/-- Core operations that leave memory unchanged and do not panic. -/
@[expose] def isCalm : CoreCallOp → Bool
  | .sliceIntoIter | .rangeIntoIter
  | .vecLen | .vecDeref | .vecDerefMut
  | .sliceLen | .sliceGetUncheckedRangeTo | .sliceGetUncheckedRangeFrom
  | .sliceGetUncheckedRange | .sliceGetUncheckedIndex | .strAsBytes
  | .usizeUncheckedSub | .intFrom _ _ _ _ | .intTryFrom _ _ _ _
  | .intToLeBytes _ _ | .intFromLeBytes _ _ | .intToBeBytes _ _
  | .intFromBeBytes _ _ | .intToNeBytes _ _ | .intFromNeBytes _ _
  | .memSizeOf _ | .arrayEq _ _ | .partialEqNe _ => true
  | _ => false

theorem isCalm_ok {op : CoreCallOp} (h : isCalm op = true) :
    Calm m (coreRun vt m op args d) := by
  induction op with
  | sliceIntoIter => exact (isId_ok rfl).1
  | rangeIntoIter => exact (isId_ok rfl).1
  | vecLen => exact calm_vecLen
  | vecDeref => exact calm_vecDeref
  | vecDerefMut => exact calm_vecDerefMut
  | _ =>
    first
    | exact nomatch (show false = true from h)
    | exact .value (r := execCoreCallOp m _ args d) rfl

/-- Core operations that leave memory unchanged. -/
@[expose] def readsOnly : CoreCallOp → Bool
  | .vecIndex | .vecIndexMut => true
  | op => isCalm op

theorem readsOnly_ok {op : CoreCallOp} (h : readsOnly op = true) :
    Keeps m (coreRun vt m op args d) := by
  induction op with
  | vecIndex => exact keeps_vecIndex
  | vecIndexMut => exact keeps_vecIndexMut
  | _ => exact Calm.keeps (isCalm_ok h)

end

end Anneal.EquivV2
