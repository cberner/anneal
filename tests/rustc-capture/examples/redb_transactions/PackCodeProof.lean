-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PackCode

namespace MVCC.PackCode

theorem promotion : Promotion := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro ds limit
  rcases limit with h | h <;> subst ds <;> rfl

theorem scan : Scan := ⟨rfl, rfl, rfl, rfl⟩

theorem collect : Collect :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem skip : Skip := ⟨rfl, rfl, rfl, rfl⟩
theorem leaf : Leaf := ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
theorem branch : Branch := ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
theorem release : Release := ⟨rfl, rfl⟩

theorem inventory : Inventory :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law :=
  ⟨promotion, scan, collect, skip, leaf, branch, release, inventory⟩

end MVCC.PackCode
