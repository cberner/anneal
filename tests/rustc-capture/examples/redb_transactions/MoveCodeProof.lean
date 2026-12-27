-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveCode

namespace MVCC.MoveCode

theorem builders : Builders := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem plan : Plan := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem forward : Forward := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem relocate : Relocate := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem inventory : Inventory := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law :=
  ⟨builders, plan, forward, relocate, inventory⟩

end MVCC.MoveCode
