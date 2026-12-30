-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpanRun
import DeviceCallClient

namespace MVCC.SpanRun.Client
open DeviceCall Buddy Pages

theorem positions {l p} (checked : Checked l p) {M} (i : Invocation M State)
    (start : Started (request l p) i) :
    (i.view.read i.input.after).locals 0 =
      .span (address l (page p)) (address l (page p) + capacity l.size p) := by
  have result := (DeviceCall.Client.outcome checked.range start).1
  unfold stop at result
  rw [capacity, Nat.mul_comm l.size]
  exact result

-- The order-one page at index zero immediately precedes the
-- order-zero page at index two, even with nonzero padding.
def header : Layout := ⟨4096, 65536, 512, 4096⟩

theorem adjacent (law : Law) :
    Checked header 576460752303423488 ∧
    stop header (page 576460752303423488) = address header (page 2) ∧
    address header (page 1) < stop header (page 576460752303423488) :=
  ⟨law _ _ (by decide) (by decide), rfl, by decide⟩

end MVCC.SpanRun.Client
