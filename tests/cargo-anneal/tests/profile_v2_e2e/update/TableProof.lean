-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableAdd
import TableRemove
import ReachNext

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {ins del : Direct.Instance} {f : Feed.Supply}
    {x : τ} {d : Directory} {sum : BitVec 128} {h : Nat} {t : View}
    {k v : Bytes}

def Plans (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) :=
  ∀ (τ : Type) (db : Direct.Backend τ), db.Contract c →
    ∀ (s : Snapshot τ) (f : Feed.Supply) k value, Ready db c s →
      Space fixed c cmp pick db s f k value →
      Planned fixed c cmp pick ins del db s f k value

theorem Plans.edits (proof : Plans fixed c cmp pick ins del) :
    Edits fixed c cmp pick ins del :=
  fun τ db contract s f k value ok space =>
    (proof τ db contract s f k value ok space).1

-- Decide which deletion theorem applies from the actual input rows.
-- The service agreement itself makes no corresponding case assumption.
theorem plans (first : Reach.AfterFirst c)
    (feed : Feed.Observed fixed c cmp pick ins del (Output fixed c cmp))
    (machine : Machine.Forward fixed c cmp pick ins del (Output fixed c cmp)) :
    Plans fixed c cmp pick ins del := by
  intro τ db contract s f k value ok space
  obtain ⟨x, d, h, tree, sum⟩ := s
  cases tree with
  | none =>
    have zero : h = 0 := ok.valid
    subst h
    cases value with
    | none => exact empty machine.1 contract ok space
    | some v => exact create machine.2.1 first contract ok space
  | some t =>
    cases value with
    | some v => exact add feed.1 machine.2.2.2.1 contract ok space
    | none =>
      obtain ⟨typed, reserve⟩ := space
      by_cases gone : lookup k t.rows = none
      · exact absentKey feed.2.2 machine.2.2.1 contract ok typed gone
      · exact remove feed.2.1 machine.2.2.2.2 contract ok typed gone (reserve gone)

end Update.Table
