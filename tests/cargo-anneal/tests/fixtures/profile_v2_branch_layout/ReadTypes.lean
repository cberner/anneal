-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CountSpec

namespace ReadTypes
open ReadMir Trusted.MirSemantics Trusted.MirAst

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

private theorem valid : Checked program.bodies (.leaf, .leaf) := by
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  exact ⟨_, rfl⟩

theorem all : programRecTysAdmittedV2 program = true := checked rfl valid

theorem count : BodyStaticAdmittedTb program body_3 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem key : BodyStaticAdmittedTb program body_7 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem keyEnd : BodyStaticAdmittedTb program body_1 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem valueEnd : BodyStaticAdmittedTb program body_2 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem valueRange : BodyStaticAdmittedTb program body_4 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem ranges : BodyStaticAdmittedTb program body_6 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem valueStart : BodyStaticAdmittedTb program body_8 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem keyStart : BodyStaticAdmittedTb program body_9 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem entry : BodyStaticAdmittedTb program body_5 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

end ReadTypes
