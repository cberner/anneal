-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardMapSpec
import Init.RCases

-- A client of the public observation contract can read the exact
-- erase request from the returned memory, even with duplicate values.
namespace Update.Machine
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open Trusted.MirSemantics

variable {r : Result} {fixed : Bool} {a : Memory.Pages}
  {c : Config} {j : RemovePath.Job} {k : Bytes} {old : Option Bytes}

theorem pendingClient (obs : Memory.Releases a r)
    (got : Removed fixed c j k old r) (later : j.delayed = true) :
    ∃ i v, old = some v ∧ j.xs[i]? = some (k, v) ∧
      Memory.owed a r.out = some (some ⟨j.a.p, i, c.keyWidth⟩) ∧
      j.pending = [⟨j.a.p, .erase j.xs [i] true⟩] := by
  obtain ⟨i, v, _, slot, prev, seen, drop⟩ := got
  have actual := obs.2 _ _ _ _ _ _ seen
  rw [Guard.source, ite_eq_left later] at actual
  rw [Guard.Drops, ite_eq_left later] at drop
  exact ⟨i, v, prev, slot, actual, drop.2⟩

theorem immediateClient (obs : Memory.Releases a r)
    (got : Removed fixed c j k old r) (done : j.delayed = false) :
    Memory.owed a r.out = some none ∧ j.pending = [] := by
  obtain ⟨i, v, _, _, _, seen, drop⟩ := got
  have actual := obs.2 _ _ _ _ _ _ seen
  rw [Guard.source, done] at actual
  rw [Guard.Drops, done] at drop
  cases tag : j.own <;> rw [tag] at actual <;> exact ⟨actual, drop.2⟩

theorem insertClient {s w} (obs : Memory.Releases a r)
    (reads : r.Reads fixed s old) (got : Replaced fixed w old r) :
    Memory.owed a r.out = some none := by
  cases old with
  | none => exact obs.1 reads
  | some v =>
    obtain ⟨seen, _, plain⟩ := got v rfl
    have action := obs.2 w.tip.a.c w.tip.a.p w.tip.a.page w.tip.x.i v
      (Guard.which w.tip.own w.base.2) seen
    cases h : Guard.which w.tip.own w.base.2 with
    | pending => exact False.elim (plain h)
    | copy | retained | shared => rw [h] at action; exact action

end Update.Machine
