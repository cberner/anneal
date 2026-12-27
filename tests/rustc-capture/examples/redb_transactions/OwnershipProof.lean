-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OwnershipCode

namespace MVCC.OwnershipCode

theorem init : InitSet := ⟨rfl, rfl, rfl, rfl⟩
theorem index : Index := ⟨rfl, rfl⟩
theorem setPaths : SetPaths := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem identity : Identity := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem ordering : Compare := ⟨rfl, rfl, rfl, rfl⟩
theorem address : Address := ⟨rfl, rfl, rfl⟩

theorem law : Law := ⟨init, index, setPaths, identity, ordering, address⟩

end MVCC.OwnershipCode
