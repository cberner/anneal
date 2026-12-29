-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditHistory
import TableRunSpec

namespace SplitEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (c row pick)
open WriterPage (page)


def start : Table.Snapshot Cache := ⟨prior, dir, 0, tree, 5⟩

theorem current : Table.Ready backend c start := by
  refine ⟨fun _ => rfl, starts.1, starts.2.1, by decide, ?_⟩
  intro t same
  cases Option.some.inj same
  refine ⟨starts.2.2, ?_⟩
  intro p h
  cases List.eq_of_mem_singleton h
  constructor
  · intro xs loc
    change some (Spec.Node.leaf old) = some _ at loc
    cases loc
    intro x mem
    change x ∈ [row 0 8, row 1 9, row 3 11] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact (by decide)
  · intro ps ks loc
    cases loc

theorem room : Table.Space true c compareWords pick backend start feed
    key (some value) := by
  have run := submit (fun _ => True) trivial
  refine ⟨run.2.1.1, ?_⟩
  intro b seen
  have same : image = b := Option.some.inj seen
  cases same
  intro xs stored pos seek
  have entries : old = xs := Option.some.inj stored
  cases entries
  have gap : (2, false) = pos := Option.some.inj seek
  cases gap
  exact run.2.2

end SplitEdit
