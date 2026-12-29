-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalSpec
import SplitEditHistory

namespace SplitEdit
open Spec TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (c)
open Descent.Physical

-- Both allocated leaves and the retirement precede the root.
-- Splitting the window early cannot be compensated by the root.
example : Matches backend c history 0 3 plan.q.subtree := by
  exact ⟨Nat.zero_le _, by decide, rfl⟩

example : Matches backend c history 3 4 plan.q.root := by
  exact ⟨by decide, by decide, rfl⟩

example : ¬Matches backend c history 0 2 plan.q.subtree := by
  rintro ⟨_, _, eq⟩
  cases eq

example : ¬Matches backend c history 0 4 plan.q.subtree := by
  rintro ⟨_, _, eq⟩
  cases eq

-- The counter advances the same number of times in each case.
private def change (n : Nat) (p : Page) (data : Option Bytes) :=
  { history with writes := history.writes.set n (p, data) }

example : ¬Matches backend c (change 0 (target 3) (some (leafBytes 0 8)))
    0 3 plan.q.subtree := by
  rintro ⟨_, _, eq⟩
  cases eq

example : ¬Matches backend c (change 1 (target 3) (some (leafBytes 2 8)))
    0 3 plan.q.subtree := by
  rintro ⟨_, _, eq⟩
  cases eq

example : ¬Matches backend c (change 1 (target 3) none) 0 3 plan.q.subtree := by
  rintro ⟨_, _, eq⟩
  cases eq

example : ¬Matches backend c (change 2 WriterPage.page (some (leafBytes 0 8)))
    0 3 plan.q.subtree := by
  rintro ⟨_, _, eq⟩
  cases eq

end SplitEdit
