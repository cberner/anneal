-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinishCode

namespace MVCC.FinishCode

theorem commit : Commit := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem latch : Latch := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem abort : Abort := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem rollback : Rollback := ⟨rfl, rfl, rfl, rfl⟩
theorem drops : DropPaths := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem checks : Checks := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem pages : Pages := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem drains : DrainsAll := by
  intro Page ps
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rw [drain, pages.2.2.2.1, ih]
    rfl

theorem law : Law := ⟨commit, latch, abort, rollback, drops, checks, pages, drains⟩

end MVCC.FinishCode
