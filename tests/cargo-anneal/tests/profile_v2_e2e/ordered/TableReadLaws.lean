-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableMetadata
import TableReadCode
import LookupVerify
import UpdateBuild

namespace TableRead
open Spec Dispatch

-- Specialize the wrapper to the unique execution on this cached tree.
-- A constant response is enough to expose any different return value.
private theorem result {tb fixed c cmp s name tree k fault v}
    (point : ∀ out, Point.Execution fixed c cmp s fault tree k out ↔ out = v) :
    ∀ out, Get (program tb) fixed c cmp s name tree k fault out ↔ out = v := by
  obtain ⟨b, pos, _, run⟩ := forward tb fixed name tree k
  intro out
  constructor
  · rintro ⟨d, reply, slot, call, returns⟩
    cases Option.some.inj (slot.symm.trans pos)
    let f : Scan.Typed.Invoke := fun _ _ => some reply
    have answer := returns f 0 rfl
    rw [run] at answer
    exact (Option.some.inj answer).symm.trans ((point reply).mp call)
  · rintro rfl
    refine ⟨b, _, pos, (point _).mpr rfl, ?_⟩
    intro f mapper atGet
    rw [run, atGet]

theorem law : Law := by
  refine ⟨code, forward, ?_⟩
  intro tb fixed c cmp types order s h root valid small name req
  have point := Point.lookupLaw types order
  cases root with
  | none =>
    have init := point.2.1 req
    refine ⟨init, empty tb fixed name req.hint, ?_⟩
    intro k _
    exact ⟨rfl, fun fault => result ((init.2 k).2 c cmp s fault)⟩
  | some t =>
    rw [Update.singleton] at small ⊢
    obtain ⟨_, _, image, stored, created, read⟩ := point.2.2 s h t valid small req
    refine ⟨image, stored, created, live tb fixed name req _ _, ?_⟩
    intro k typed fault
    obtain ⟨reply, trace, correct, outcome⟩ := read k typed fault
    exact ⟨reply, trace, correct, outcome, result outcome.2.1⟩

end TableRead
