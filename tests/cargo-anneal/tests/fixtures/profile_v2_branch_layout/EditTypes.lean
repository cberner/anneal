-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditMir
import SharedHeap
import SharedTypes
import Trusted.MirSemantics.Boundary
import Init.Data.List.Lemmas

namespace EditTypes
open EditMir SharedHeap Trusted.MirAst Trusted.MirSemantics

-- Carry the binder tables across chunks so that a repeated layout ID is
-- checked against earlier locals, including those in other bodies.
theorem all : programRecTysAdmittedV2 program = true := by
  have valid : (recAdmitWalkListV2 none (bodiesLocalTysV2 program.bodies)
      (.leaf, .leaf)).isSome = true := by
    simp only [program, bodiesLocalTysV2, body_1, List.append_eq,
      List.append_assoc]
    repeat refine ReadTypes.chunk rfl ?_
    rfl
  rw [programRecTysAdmittedV2, ite_eq_left
    (show program.vtables.isEmpty = true from rfl), recTysAdmittedV2,
    ← Option.some_get valid]

theorem replace : BodyStaticAdmittedTb program body_0 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  unfold storageAnnotationsInBounds
  rw [all, show body_0.locals.length = 128 from rfl]
  rfl

theorem dynTypes (vts : List VTableDesc) (ts : List MirTy) :
    tyListDynTraitIdsAdmittedV2 vts ts =
      ts.all (tyDynTraitIdsAdmittedV2 vts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [tyListDynTraitIdsAdmittedV2, ih, List.all_cons]

-- Rewrite the recursive pointer check so it too can use List.any_append.
theorem handlePointers (ts : List MirTy) :
    tyListHasHandleSlicePtrV2 ts = ts.any tyHasHandleSlicePtrV2 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [tyListHasHandleSlicePtrV2, ih, List.any_cons]

-- The insert body has 483 locals. Keep the capture's chunks separate
-- when reducing each check to stay within Lean's recursion limit.
private theorem insertLocals :
    body_1.locals.length = 483 ∧
    body_1.locals.all isSupportedTbLocalTy = true ∧
    body_1.locals.any containsIteratorV2 = false ∧
    body_1.locals.any tyHasHeapHandleTb = false ∧
    tyListHasHandleSlicePtrV2 body_1.locals = false ∧
    body_1.locals.any isTxnLocal = false ∧
    tyListDynTraitIdsAdmittedV2 program.vtables body_1.locals = true := by
  simp only [body_1, dynTypes, handlePointers,
    List.append_eq, List.length_append, List.all_append, List.any_append]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem insert : BodyStaticAdmittedTb program body_1 = true := by
  let ⟨len, supported, noIter, noHeap, noPtrs, noTxn, dyn⟩ := insertLocals
  have it : bodyIteratorUsesValidV2 body_1 = true := ReadTypes.iterators noIter
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  unfold storageAnnotationsInBounds bodyMixesHeapHandleAndRawPtrTb
  unfold programVTablesAdmittedV2 bodyDynTraitIdsAdmittedV2
  rw [all, len, supported, it, noHeap, noPtrs, noTxn, dyn,
    show vtablesHaveHeapHandleTb program.vtables = false from rfl,
    Bool.and_false]
  decide

private theorem ofAll {bs : List Body} {i : Nat} {b : Body}
    (checked : bs.all (BodyStaticAdmittedTb program) = true)
    (lookup : Trusted.MirSemantics.getElem? bs i = some b) :
    BodyStaticAdmittedTb program b = true := by
  induction bs generalizing i with
  | nil => cases lookup
  | cons a bs ih =>
    have pair := Bool.and_eq_true_iff.mp checked
    cases i with
    | zero =>
      cases lookup
      exact pair.1
    | succ _ => exact ih pair.2 lookup

theorem body (i : Nat) (b : Body)
    (lookup : Trusted.MirSemantics.getElem? program.bodies i = some b) :
    BodyStaticAdmittedTb program b = true := by
  have bodies : program.bodies.all (BodyStaticAdmittedTb program) = true := by
    refine Bool.and_eq_true_iff.mpr ⟨replace, ?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨insert, ?_⟩
    simp only [List.all_cons]
    unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
    rw [all]
    rfl
  exact ofAll bodies lookup

theorem value : BodyStaticAdmittedTb program body_9 = true :=
  body 9 body_9 rfl

theorem key : BodyStaticAdmittedTb program body_12 = true :=
  body 12 body_12 rfl

end EditTypes
