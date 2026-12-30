-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimPolicy

namespace MVCC.TrimWithdraw
open FileSpace BitmapOps BitmapPool

-- A shrink changes leaf bits in several planes. Count a physical
-- position once even when its surviving half now has another order.
abbrev removed := FileSpace.removed

def Law :=
  ∀ s a b region lo hi xs ys,
    Remove region lo hi a b → Lists a xs → Buddy.Available s xs → Contents b ys →
    lo ≤ hi ∧ Buddy.Prepare s xs ys ∧ Buddy.Available s ys ∧
      ∀ r i, unused ys r i ↔ unused xs r i ∧ ¬removed region lo hi r i

end MVCC.TrimWithdraw
