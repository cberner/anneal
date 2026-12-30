-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GapSpec

namespace InsertRun.Examples
open Spec

-- The new row sits between the last pending insert and an opening
-- successor in another leaf. Equality with either neighbor must fail.
theorem ascending (tb : Bool) :
    let s : State := ⟨false, [], [([], [])], [([1], [10])], [([3], [30])]⟩
    Rejects (program tb) false s [1] true ∧
    Rejects (program tb) false s [2] false ∧
    Rejects (program tb) false s [3] true := by
  cases tb <;> exact ⟨rfl, rfl, rfl⟩

-- Compare little-endian 255 and 256 numerically. The front insert
-- overrides the opening successor, even when the latter is absent.
theorem descending (tb : Bool) :
    let s : State := ⟨true, [], [], [(little 8 256, little 8 7)], []⟩
    Rejects (program tb) true s (little 8 255) false ∧
    Rejects (program tb) true s (little 8 256) true ∧
    Rejects (program tb) true s (little 8 257) true := by
  cases tb <;> exact ⟨rfl, rfl, rfl⟩

theorem empty (tb fixed d : Bool) :
    let s : State := ⟨d, [], [], [], []⟩
    Rejects (program tb) fixed s (if fixed then little 8 0 else []) false := by
  cases tb <;> cases fixed <;> cases d <;> rfl

end InsertRun.Examples
