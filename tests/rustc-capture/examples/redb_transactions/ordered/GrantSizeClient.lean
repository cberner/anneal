-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrantSize

namespace MVCC.GrantSize.Client

example : units 4096 0 = 0 ∧ exactPower 0 = false ∧ order 4096 0 = 0 := ⟨rfl, rfl, rfl⟩
example : order 4096 4096 = 0 := rfl
example : order 4096 4097 = 1 := rfl
example : order 4096 8192 = 1 := rfl
example : order 4096 8193 = 2 := rfl

theorem tooSmall (law : Law) {p} (atOne : (Pages.page p).order = 1) :
    ¬8193 ≤ Pages.capacity 4096 p := by
  intro fit
  have bad := (law.2.2 4096 8193 (by decide) (by decide)).1.minimal 1
  rw [Pages.capacity, atOne] at fit
  exact (by decide : ¬order 4096 8193 ≤ 1) (bad fit)

end MVCC.GrantSize.Client
