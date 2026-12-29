-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LastBlocks
import TableInput
import TableChoice

namespace Last
open WriterPage (page)
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (c pick supply)
open FirstInsert (key value image)
open Update.Descent

noncomputable def initial : Table.Snapshot Cache :=
  ⟨prior, dir, 0, tree, 999⟩

theorem ready : Table.Ready backend c initial := by
  refine ⟨tracked, starts.1, starts.2.1, by decide, ?_⟩
  intro t same
  cases Option.some.inj same
  refine ⟨starts.2.2, ?_⟩
  intro p h
  cases List.eq_of_mem_singleton h
  constructor
  · intro xs loc
    change some (Spec.Node.leaf rows) = some _ at loc
    cases loc
    intro x mem
    cases List.eq_of_mem_singleton mem
    decide
  · intro ps ks loc
    cases loc

theorem room : Table.Space true c compareWords pick backend initial supply
    (key true) none := by
  refine ⟨fun _ => rfl, ?_⟩
  intro _ bs read xs stored pos seek
  have img : image true = bs := Option.some.inj read
  cases img
  have rowsEq : rows = xs := Option.some.inj stored
  cases rowsEq
  have found : (0, true) = pos := Option.some.inj seek
  cases found
  refine ⟨?_, trivial⟩
  intro h
  change Disposition.delete = .rebuild at h
  cases h

theorem selected {d : Subcall}
    (link : BoundTo true c compareWords pick backend initial supply (key true) none d) :
    d = descent := by
  cases d with
  | idle | put => cases link
  | miss =>
    exact False.elim (Table.exclusive (Table.succeeded link)
      (submit (fun _ => True) trivial))
  | cut g route =>
    obtain ⟨j, w, a, i, v, ret, ids, old, guard, _, accounts⟩ := link
    have eq : (j, w, a) = (job, .leaf, Hit.root) :=
      (ret (fun z => z = (job, .leaf, Hit.root))).mp (submit _ rfl)
    obtain ⟨rfl, rest⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    have ix : [0] = [i] := ids
    cases (List.cons.inj ix).1
    have entry : some (key true, value true) = some (key true, v) := old
    cases (Prod.mk.inj (Option.some.inj entry)).2
    have same : g = saved := guard
    cases same
    cases accounts.issued
    rfl

-- Changing only the in-place grant leaves the search unchanged.
-- A route for this other grant cannot witness the caller's request.
example : let other := { job with allow := false }
    other.start = job.start ∧ ¬(Publish.Route.tip other).Follows c job job.start := by
  refine ⟨rfl, ?_⟩
  intro h
  have bad : false = true := congrArg RemovePath.Job.allow h.1
  cases bad

end Last
