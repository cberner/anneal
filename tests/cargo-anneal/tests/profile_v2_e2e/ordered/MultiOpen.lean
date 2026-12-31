-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiOpenSpec
import ScanBounds
import ScanCalls

namespace TableProgress.Multi
open Spec Dispatch Point TableApi

private theorem created {f} (i : Image f (some 0)) (t) (src : i.source = some t) :
    Created i t := by
  have start : Scan.Starts i.world i.source .unbounded .unbounded
      (Scan.opened t.root .unbounded .unbounded .pending .pending) := by
    rw [src]
    exact Scan.range_bounds t.root .unbounded .unbounded
  refine ⟨Scan.from_present t.root .unbounded .unbounded, start, ?_⟩
  intro u run
  have same := (Scan.deterministic i.world run start).1
  cases same
  rfl

private theorem construct (f g bs raw) (group : Group f) : Constructed g bs raw group := by
  cases group with
  | leaf key n fits =>
    have pos : 1 ≤ bias + n := Nat.lt_add_right _ (by decide : 0 < bias)
    exact ⟨⟨rfl, .no 10 rfl (Nat.not_lt_of_ge pos) (.done 1 rfl)⟩, rfl⟩
  | branch i t sum src fits => exact ⟨created i t src, rfl, fun _ => rfl⟩

theorem opening : Opening := by
  refine ⟨?_, ?_, construct⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      _, rfl, Scan.Mir.memberWords51, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      _, rfl, Scan.Mir.memberSlices51, rfl, rfl, rfl, rfl, rfl⟩

end TableProgress.Multi
