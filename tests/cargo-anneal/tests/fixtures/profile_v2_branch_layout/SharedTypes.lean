-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageInputSpec
import Init.Data.List.Lemmas

namespace ReadTypes
open Trusted.MirSemantics Trusted.MirAst

abbrev Tables := NatTrieV2 MirTy × NatTrieV2 Unit

theorem append {xs : List MirTy} (ys : List MirTy)
    {a b : Tables} (h : recAdmitWalkListV2 none xs a = some b) :
    recAdmitWalkListV2 none (xs ++ ys) a =
      recAdmitWalkListV2 none ys b := by
  induction xs generalizing a with
  | nil =>
    have eq : a = b := Option.some.inj h
    rw [eq]
    rfl
  | cons x xs ih =>
    rw [recAdmitWalkListV2] at h
    rw [List.cons_append, recAdmitWalkListV2]
    cases step : recAdmitWalkV2 none x a with
    | none => rw [step] at h; cases h
    | some c =>
      rw [step] at h
      exact ih h

theorem joinWalk {xs ys : List MirTy} {a b c : ReadTypes.Tables}
    (h : recAdmitWalkListV2 none xs a = some b)
    (t : recAdmitWalkListV2 none ys b = some c) :
    recAdmitWalkListV2 none (xs ++ ys) a = some c :=
  (ReadTypes.append ys h).trans t

def Checked (bs : List Body) (a : Tables) : Prop :=
  ∃ b, recAdmitWalkListV2 none (bodiesLocalTysV2 bs) a = some b

theorem step {body : Body} {bs : List Body} {a b : Tables}
    (h : recAdmitWalkListV2 none body.locals a = some b)
    (next : Checked bs b) :
    Checked (body :: bs) a := by
  let ⟨c, ok⟩ := next
  exact ⟨c, (append _ h).trans ok⟩

theorem checked {p : Program} (vt : p.vtables = [])
    (valid : Checked p.bodies (.leaf, .leaf)) :
    programRecTysAdmittedV2 p = true := by
  let ⟨_, ok⟩ := valid
  unfold programRecTysAdmittedV2
  rw [vt]
  change recTysAdmittedV2 (bodiesLocalTysV2 p.bodies) = true
  rw [recTysAdmittedV2, ok]

-- Large captures split long local lists into chunks. Keep the recursive
-- type tables from the preceding chunk when checking the rest.
theorem chunk {xs ys : List MirTy} {a b : Tables}
    (step : recAdmitWalkListV2 none xs a = some b)
    (rest : (recAdmitWalkListV2 none ys b).isSome = true) :
    (recAdmitWalkListV2 none (xs ++ ys) a).isSome = true := by
  rw [append ys step]
  exact rest

theorem iterators {b : Body} {i : Nat} {ts : List MirTy}
    (h : ts.any containsIteratorV2 = false) :
    iteratorUsesValidFromV2 b i ts = true := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    rw [List.any_cons] at h
    let ⟨head, tail⟩ := Bool.or_eq_false_iff.mp h
    rw [iteratorUsesValidFromV2, head, ih tail]
    rfl

end ReadTypes
