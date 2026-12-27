-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonCode

namespace MVCC.HorizonCode

theorem tracker : Tracker := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem work : Work := ⟨rfl, rfl, rfl⟩
theorem purge : Purge := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem before : Before := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem after : After := ⟨rfl, rfl, rfl⟩

theorem law : Law :=
  ⟨tracker, work, purge, before, after⟩

end MVCC.HorizonCode
