-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FreeTail
import FreeOrderClient

namespace MVCC.FreeTail.Client
open MergePlan.Client FreeOrder.Client BitmapOps

-- One occupied page, a one-page hole, and a free two-page block.
-- Moving the hole before the occupied page shortens the suffix.
def gap := BitmapOps.put (BitmapOps.put closed first false)
  (Buddy.buddy (Buddy.parent first)) false

example : blocks both full 0 = [⟨0, 1, 1⟩, ⟨0, 1, 0⟩] := rfl
example : count (blocks both full 0) = 3 := rfl
example : count (blocks gap full 0) = 2 := rfl
example : count (blocks (BitmapOps.put closed ⟨0, 0, 2⟩ false) full 0) = 4 := rfl
example : count (blocks closed full 0) = 0 := rfl

end MVCC.FreeTail.Client
