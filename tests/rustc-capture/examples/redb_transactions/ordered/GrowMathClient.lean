-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowMath

namespace MVCC.GrowMath.Client
open FileGrowth

theorem large (law : Law) {f x k} (ok : Input f x k)
    (old : x.full = 0) (bigger : x.slots f ≤ 2 ^ k * 2) :
    (after f x k).slots f = x.slots f + 2 ^ k * 2 := by
  rw [(law _ _ _ ok).expanded.slots, target, route, ite_eq_left old, demand]
  exact Nat.max_eq_right (by rw [Nat.mul_two]; exact Nat.add_le_add_left bigger _)

-- Fitting the final length alone does not justify the earlier
-- arithmetic. The maximum partial sum may still include the tail.
theorem intermediate (law : Law) {f x k} (ok : Input f x k) :
    current f x + 2 * region f - portion f x < word :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (law _ _ _ ok).bounds.sum

end MVCC.GrowMath.Client
