-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateProbeSpec
import UpdateRouting
import LookupObserve

namespace Update
open Spec TreeFlow TreeEdit PageLog

theorem probes {c cmp} (order : KeyOrder c cmp) : ProbeLaw c cmp := by
  intro d s h v t k hit base root seen
  have present := base.1.2.2
  have image := base.image
  clear base
  induction t generalizing h v with
  | stop p page xs i q own =>
    obtain ⟨loc, read, _⟩ := seen
    obtain ⟨ok, sorted⟩ := fields present loc read
    obtain ⟨_, _, run, _⟩ := (Point.routing false order).1 page xs ok sorted k
    obtain ⟨_, visits, _⟩ := run.2.2.1
    have same : probe c cmp k page false = position cmp k (xs.map Prod.fst) := by
      unfold probe
      rw [ok.header.count.read, run.2.1]
      exact Point.checkedSample visits
    rw [Sampled, Selected, same]
  | frame p page ps ks i child after ih =>
    obtain ⟨loc, read, index, lower, _⟩ := seen
    obtain ⟨n, vs, _, rfl, partition, _, _, sub⟩ :=
      image.ofBranch ((congrArg d root.symm).trans loc)
    obtain ⟨valid, _, branch⟩ := present _ _ loc
    obtain ⟨raw, found, ok⟩ := Fields.branch_fields branch valid
    cases found.symm.trans read
    have live : Spec.live vs := fun x mem => (sub x mem).nonempty present
    obtain ⟨_, _, _, _, run, _⟩ :=
      (Point.routing false order).2 p _ _ _ _ ok partition live k
    obtain ⟨_, visits, _⟩ := run.2.2.2.2
    have same : probe c cmp k page true = position cmp k ks := by
      unfold probe
      rw [ok.header.count.read, run.2.1]
      exact Point.checkedSample visits
    rw [List.getElem?_map] at index
    cases atNode : vs[i]? with
    | none => rw [atNode] at index; cases index
    | some next =>
      rw [atNode] at index
      have atRoot : next.root = child.p := Option.some.inj index
      have inside := sub next (List.mem_of_getElem? atNode)
      have below := ih n next atRoot.symm lower inside
      rw [Sampled, Selected, same]
      exact ⟨fun run => ⟨run.1, below.mp run.2⟩, fun run => ⟨run.1, below.mpr run.2⟩⟩

end Update
