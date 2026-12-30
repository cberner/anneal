-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimRecord
import TrimWithdrawClient

namespace MVCC.TrimRecord.Client
open FileSpace TrimWithdraw.Client MergePlan.Client

-- Reserving either side of a free order-one block is possible.
-- The two requests cannot use the same worker record.
theorem bothSides (law : Law) (r) (layout : RegionLimits.Contains r 0 both) :
    (∃ ts, Bound both third ts) ∧ (∃ ts, Bound both fourth ts) :=
  ⟨(law.2 r both third layout).1 _ (.split rfl (.mark rfl)),
    (law.2 r both fourth layout).1 _ (.split rfl (.mark rfl))⟩

theorem swapped {ts} (left : Bound both third ts) (right : Bound both fourth ts) :
    False := by
  cases left with
  | mark bit _ => cases bit
  | split _ first _ =>
    cases right with
    | mark bit _ => cases bit
    | split _ second _ => cases first.2.symm.trans second.2

end MVCC.TrimRecord.Client
