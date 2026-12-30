-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageWord

namespace MVCC.PageWord.Client
open Pages

-- Redb stores a page index measured in blocks of this order.
-- With the same index a request one byte past the boundary has
-- twice the capacity and a different starting base page.
def g : AllocCells.Geometry := ⟨4096, 32768, 0⟩

theorem boundary :
    word g 4096 0 1 = 1 ∧ word g 4097 0 1 = 576460752303423489 ∧
    (page (word g 4096 0 1)).start = 1 ∧
    (page (word g 4097 0 1)).start = 2 ∧
    capacity g.size (word g 4097 0 1) = 8192 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem top (law : Law) : Encoded ⟨1048575, 0, 20⟩ :=
  law.1 _ (by unfold Spec.Page.valid; decide)

end MVCC.PageWord.Client
