-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageInputSpec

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

end ReadTypes
