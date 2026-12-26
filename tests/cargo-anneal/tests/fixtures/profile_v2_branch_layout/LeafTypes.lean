-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafMir
import SharedTypes
import Init.Data.List.Lemmas

namespace LeafTypes
open LeafMir Trusted.MirAst Trusted.MirSemantics

-- The append body has 185 locals. Split the recursive checks at the
-- capture's list boundary so each half reduces within Lean's depth limit.
private theorem joinWalk {xs ys : List MirTy} {a b c : ReadTypes.Tables}
    (h : recAdmitWalkListV2 none xs a = some b)
    (t : recAdmitWalkListV2 none ys b = some c) :
    recAdmitWalkListV2 none (xs ++ ys) a = some c :=
  (ReadTypes.append ys h).trans t

private theorem valid : ReadTypes.Checked program.bodies (.leaf, .leaf) := by
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step (joinWalk rfl rfl) ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  exact ⟨_, rfl⟩

theorem all : programRecTysAdmittedV2 program = true :=
  ReadTypes.checked rfl valid

private theorem joinLocals {xs ys : List MirTy} {n : Nat}
    (len : xs.length + ys.length = n)
    (lx : xs.all isSupportedTbLocalTy = true)
    (ly : ys.all isSupportedTbLocalTy = true)
    (ix : xs.any containsIteratorV2 = false)
    (iy : ys.any containsIteratorV2 = false) :
    (xs ++ ys).length = n ∧ (xs ++ ys).all isSupportedTbLocalTy = true ∧
      (xs ++ ys).any containsIteratorV2 = false := by
  rw [List.length_append, len, List.all_append, lx, ly, List.any_append, ix, iy]
  exact ⟨rfl, rfl, rfl⟩

theorem appendLocals :
    body_1.locals.length = 185 ∧ body_1.locals.all isSupportedTbLocalTy = true ∧
      body_1.locals.any containsIteratorV2 = false :=
  joinLocals rfl rfl rfl rfl rfl

private theorem appendStorage : storageAnnotationsInBounds body_1 = true := by
  unfold storageAnnotationsInBounds
  rw [appendLocals.1]
  rfl

private theorem iterators {b : Body} {i : Nat} {ts : List MirTy}
    (h : ts.any containsIteratorV2 = false) :
    iteratorUsesValidFromV2 b i ts = true := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    rw [List.any_cons] at h
    let ⟨head, tail⟩ := Bool.or_eq_false_iff.mp h
    rw [iteratorUsesValidFromV2, head, ih tail]
    rfl

theorem append : BodyStaticAdmittedTb program body_1 = true := by
  have it : bodyIteratorUsesValidV2 body_1 = true := iterators appendLocals.2.2
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all, appendLocals.1, appendLocals.2.1, it, appendStorage,
    show vtablesHaveHeapHandleTb program.vtables = false from rfl,
    Bool.and_false]
  rfl

theorem drop : BodyStaticAdmittedTb program body_2 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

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
      have eq : a = b := Option.some.inj lookup
      exact eq ▸ pair.1
    | succ _ => exact ih pair.2 lookup

theorem body (i : Nat) {b : Body}
    (lookup : Trusted.MirSemantics.getElem? program.bodies i = some b) :
    BodyStaticAdmittedTb program b = true := by
  have bodies : program.bodies.all (BodyStaticAdmittedTb program) = true := by
    change [body_0, body_1, body_2, body_3, body_4, body_5, body_6].all
      (BodyStaticAdmittedTb program) = true
    simp only [List.all_cons, append, drop]
    unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
    rw [all]
    rfl
  exact ofAll bodies lookup

end LeafTypes
