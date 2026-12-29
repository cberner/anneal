-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeSweep
import SweepPlanClient

namespace MVCC.NativeSweep.Client
open Isolation.Driver

def rows : List Row := [⟨⟨4, 0⟩, [7]⟩, ⟨⟨4, 1⟩, [8]⟩, ⟨⟨6, 0⟩, [9]⟩]

-- The pin at 1 masks both ids. After releasing it the purge horizon
-- still prevents extraction of 6. A get error at part 1 keeps only
-- the first callback and a successful scan reports id 4 once.
theorem saved :
    later Cutoff.Client.w 5 rows = some ([], []) ∧
    later { Cutoff.Client.w with refs := [] } 5 rows = some ([7, 8], [4]) ∧
    later { Cutoff.Client.w with refs := [] } 5 (rows.take 1) = some ([7], [4]) ∧
    later { Cutoff.Client.w with refs := [] } 6 rows = some ([7, 8, 9], [4, 6]) :=
  ⟨rfl, rfl, rfl, rfl⟩

end MVCC.NativeSweep.Client
