-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableRunSpec
import PlanMiddle

namespace TableExample
open Trusted.MirSemantics Trusted.Framework Spec Update Update.Machine
open WriterPage (page)
open Direct.Example (Cache backend)
open Hit (engine c held resolve resume tree dir rows supply)

def start : Table.Snapshot Cache := ⟨held, dir, 0, tree, 5⟩

theorem ready : Table.Ready backend c start := by
  refine ⟨fun _ => rfl, Hit.starts.1, Hit.starts.2.1, by decide, ?_⟩
  intro t same
  cases Option.some.inj same
  refine ⟨Hit.starts.2.2, ?_⟩
  intro p h
  cases List.eq_of_mem_singleton h
  constructor
  · intro xs loc
    change some (Spec.Node.leaf Hit.rows) = some _ at loc
    cases loc
    intro x mem
    change x ∈ [Hit.row 0 8, Hit.row 1 9, Hit.row 2 9] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact (by decide)
  · intro ps ks loc
    cases loc

theorem room : Table.Space true c compareWords Hit.pick backend start supply
    Hit.key none := by
  refine ⟨fun _ => rfl, ?_⟩
  intro _ bs read xs stored pos seek
  have pageEq : Hit.image = bs := Option.some.inj read
  cases pageEq
  have rowsEq : Hit.rows = xs := Option.some.inj stored
  cases rowsEq
  have found : (1, true) = pos := Option.some.inj seek
  cases found
  refine ⟨?_, trivial⟩
  intro _ h
  cases h

noncomputable def first : Table.Invocation State Cache :=
  ⟨engine, resume, Miss.input, Miss.adapter, resolve⟩

noncomputable def second : Table.Invocation State Cache :=
  ⟨engine, resume, Hit.input, Hit.adapter held, resolve⟩

end TableExample
