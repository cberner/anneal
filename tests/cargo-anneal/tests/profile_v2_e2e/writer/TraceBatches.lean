-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TracePartition
import EmptyCase
import TraceCollect

namespace SplitEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (c row pick)
open WriterPage (page)


open Descent Descent.Client

private theorem frames {d : Subcall} (ok : Charges.Each true c key [received]
    [plan.q.subtree] d)
    (bound : BoundTo true c compareWords pick backend start feed key (some value) d) :
    d.frames = [183] := by
  cases d with
  | idle | miss | cut => cases bound
  | put ctx ps es =>
    obtain ⟨nested, _⟩ := ok
    cases es with
    | nil => cases nested
    | cons e es =>
      obtain ⟨rest, _⟩ := nested
      cases es with
      | nil => rfl
      | cons => cases rest

noncomputable def rowOf (windows : List (List Request)) : Sample :=
  ⟨[(137, some received)], some received, windows⟩

-- Moving retirement from the returning worker to its caller
-- preserves order and count while changing who paid for it.
noncomputable def late : List (List Request) :=
  [[⟨page, .retire⟩], plan.q.subtree.take 2]

example : Charges.total late = plan.q.subtree := rfl

theorem checked {d : Subcall}
    (bound : BoundTo true c compareWords pick backend start feed key (some value) d)
    (answers : Explains true c key plan.q d)
    (law : Charges.Law true c key d) :
    Sample.Valid true c key d (rowOf [[], plan.q.subtree]) ∧
      ¬ Sample.Valid true c key d (rowOf late) := by
  obtain ⟨exactBill, _⟩ := oneBill bound answers law
  refine ⟨⟨_, _, ⟨?_, rfl⟩, rfl, rfl, exactBill⟩, ?_⟩
  · rw [frames exactBill bound]
    rfl
  · rintro ⟨_, _, _, _, windows, _⟩
    cases windows

-- Obtain the worker and the cut from the public contract for a
-- real split, including both leaf allocations and the retirement.
example : ∃ d, Sample.Valid true c key d (rowOf [[], plan.q.subtree]) ∧
    (∀ other, Charges.Each true c key [received] other d →
      other = [plan.q.subtree]) ∧
    ¬ Sample.Valid true c key d (rowOf late) := by
  obtain ⟨q, ret, _, _, d, bound, answers, law, _⟩ :=
    EmptyEdit.tables.1 Hit.base _ backend (Direct.Example.Pages.validBackend true)
      start feed key (some value) current room
  have eq : q = plan.q := (ret (· = plan.q)).mp (submit _ rfl)
  subst q
  obtain ⟨good, bad⟩ := checked bound answers law
  exact ⟨d, good, (oneBill bound answers law).2, bad⟩

end SplitEdit
