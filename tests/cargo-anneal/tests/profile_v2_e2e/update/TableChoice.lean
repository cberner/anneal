-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableRunSpec

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}

open Direct.Primitive (Action Success miss pull fetch nextWith leafAt branchAt)

-- Both operations follow the same probe through the branch array.
-- On the leaf a miss and a removal need opposite answers. This
-- argument is independent of all allocations and continuations.
private theorem separate {f : Direct.Primitive.Feed} {d s c k pick} {h p}
    {no : Driver.Search → Prop}
    {yes : RemovePath.Job × Direct.Cuts.Path × Nat → Prop}
    (a : miss f d s c h p k no) (b : pull f pick d s c k true h p yes) :
    False := by
  induction h generalizing p no yes with
  | zero =>
    rw [miss] at a
    rw [pull] at b
    cases r : s p <;> rw [r, fetch] at a b
    · exact a
    rename_i page
    cases l : leafAt d p <;> rw [l, fetch] at a b
    · exact a
    rename_i xs
    cases z : f.seek p page k false <;> rw [z, fetch] at a b
    · exact a
    rename_i pos
    cases e : xs[pos.1]? <;> rw [e, fetch] at b
    · exact b
    exact Bool.false_ne_true (a.1.1.symm.trans b.1.1)
  | succ h ih =>
    rw [miss] at a
    rw [pull] at b
    cases r : s p <;> rw [r, fetch] at a b
    · exact a
    rename_i page
    cases l : branchAt d p <;> rw [l, fetch] at a b
    · exact a
    rename_i children
    cases z : f.seek p page k true <;> rw [z, fetch] at a b
    · exact a
    rename_i pos
    cases e : children.1[pos.1]? <;> rw [e, fetch] at a b
    · exact a
    rw [nextWith] at a b
    exact ih a b

theorem exclusive {f d s c k pick h p no yes}
    (a : miss f d s c h p k no)
    (b : Direct.Primitive.delete f pick d s c h p k true yes) : False := by
  rw [Direct.Primitive.delete, nextWith] at b
  exact separate a b

theorem unique {α : Type} {a : Action α} {x y : α}
    (one : Returns a x) (two : Returns a y) : x = y :=
  (one (· = y)).mp ((two (· = y)).mpr rfl)

theorem succeeded {α : Type} {a : Action α} {x : α}
    (ok : Returns a x) : Success a :=
  (ok _).mpr True.intro

end Update.Table
