-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FreeOrder
import MergePlanClient

namespace MVCC.FreeOrder.Client
open MergePlan.Client BitmapOps

-- The four-page file has a free pair at 2 and one free page at 1.
-- The bitmap marks page zero busy. A three-page width rejects
-- the final pair even when the grid still contains its free bit.
def full : MergePlan.Region := ⟨4, 4, 2⟩

example : find both full 0 3 = some ⟨0, 1, 1⟩ := rfl
example : find both full 0 2 = some ⟨0, 1, 1⟩ := rfl
example : find both full 0 1 = some ⟨0, 1, 0⟩ := rfl
example : find both full 0 0 = none := rfl
example : find both full 0 4 = none := rfl
example : find both ⟨3, 4, 2⟩ 0 2 = none := rfl

end MVCC.FreeOrder.Client
