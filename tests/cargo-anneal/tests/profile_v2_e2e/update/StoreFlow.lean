-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import VersionedSpec
import StoreValues
import ReturnBlocks

namespace Update.Descent.Versioned
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Machine.Caller Machine.StoreFlow
open Machine.Publications (Arrived)

variable {σ τ : Type} {fixed : Bool} {k : Bytes} {d : Subcall}
    {e : Engine σ} {a : Adapter σ τ} {db : Direct.Backend τ}
    {c : Config} {id : Nat} {b : Direct.Instance} {init : Regs}
    {q : Schedule} {input : σ → Prop} {pc : Nat} {s : Regs}
    {es : List Event} {ds : List Data} {x : σ}
    {h : Payment.History τ} {pos : σ → Nat}

-- Replay the same stores for every reached prefix. The returned
-- values are consequences of the local observations even without
-- a finite budget for the concrete checker.
private theorem visible (work : Worker fixed k d e a db h pos c id b init q input)
    (reached : Arrived e a c id b init q input pc s es ds x) :
    Visible a.abi x s := by
  induction reached with
  | first start => exact (work.stores.initial _ start).visible
  | @step pc s es ds x t op j u tail rest z y path reached step take lead span ih =>
    apply ih.next (work.stores.cross reached step take lead span)
    intro xs dst next eq away
    subst op
    have raw := work.advance _ _ _ _ _ _ _ _ _ _ _ _ reached step take lead
    have seen := (raw y path span).1.1.2.2.1
    cases take with
    | finish change _ => exact seen.trans (change.trans (fresh away).symm)

theorem Worker.close (work : Worker fixed k d e a db h pos c id b init q input)
    (tail : ReturnBlocks.Worker e id b) (pc s x t v root z)
    (reached : Arrived e a c id b init q input pc s [] [] x)
    (step : Direct.step b.code pc s = some (t, .done v root))
    (lead : Lead e id pc 0 x z) :
    ReturnsAt e id z ∧ a.validExit z ∧
      a.abi.reg z 0 = some v ∧ a.abi.cell z = some root ∧ a.state z = a.state x := by
  have valid := work.exit pc s x t v root z reached step lead
  obtain ⟨stop, ret, rfl⟩ := tail.close step lead
  obtain ⟨answer, installed⟩ := (visible work reached).returned ret step
  exact ⟨stop, valid, answer, installed, rfl⟩

end Update.Descent.Versioned
