-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveCode

namespace MVCC.SaveCode

theorem register : Register := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem drop : Drop := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem pins : Pins := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem stage : Stage := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem apply : Apply := ⟨rfl, rfl, rfl, rfl⟩

theorem law : Law :=
  ⟨register, drop, pins, stage, apply⟩

end MVCC.SaveCode
