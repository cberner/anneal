-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StageCode

namespace MVCC.StageCode

theorem opened : Open := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem owners : Owners := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem closed : Close := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem reopened : Reopen := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law := ⟨opened, owners, closed, reopened⟩

end MVCC.StageCode
