-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderImage

namespace MVCC.ReaderImage.Client
open GuardOps

-- These two failures can have the same public result. They reach
-- different registration calls, even with a new outer record.
theorem different (law : Law) {M} {i : Calls M} (early : Started i (.early .tracker)) :
    ¬Started i (.early .snapshot) := by
  intro later
  cases (law.2 _ i _ early).1 _ later

theorem compensation (law : Law) {M} {i : Calls M} (opened : Started i (.build true)) :
    ¬Started i (.build false) := by
  intro failed
  cases (law.2 _ i _ opened).1 _ failed

-- The local count condition is required even on the unwinding path.
theorem limit (x : State)
    (full : 18446744073709551615 ≤ ReaderLive.count x + ReaderLive.persistent x) :
    ¬ReadService.Fits x (.build false) := Nat.not_lt_of_ge full

end MVCC.ReaderImage.Client
