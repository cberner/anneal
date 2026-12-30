-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyCalls

namespace MVCC.EarlyCalls.Client

theorem differentTargets (law : Law) {r restore s}
    (h : Bound r restore (.prepare .hold) s) :
    ¬Bound r restore (.prepare .firstFlush) s := by
  intro wrong
  have left := ((law _ _ _).2 _ h).decoded
  have right := ((law _ _ _).2 _ wrong).decoded
  cases left.symm.trans right

theorem disabled (restore s) : ¬Bound .blocked restore (.prepare .repair) s := by
  intro op
  cases op.possible

end MVCC.EarlyCalls.Client
