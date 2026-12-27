-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Subtrees

namespace MVCC.Subtrees

theorem dispatch : Dispatch := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  intro ds casesId
  rcases casesId with h | h | h <;> subst ds <;> rfl

theorem copy : Copy := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem leaf : Leaf :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem branch : Branch := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem release : Release := by
  refine ⟨rfl, rfl, ?_⟩
  intro b
  constructor
  · cases b <;> rfl
  · intro hasPage
    cases hasPage <;> rfl

theorem inventory : Inventory := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law := ⟨dispatch, copy, leaf, branch, release, inventory⟩

end MVCC.Subtrees
