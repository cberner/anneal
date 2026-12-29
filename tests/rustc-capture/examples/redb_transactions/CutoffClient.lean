-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Cutoff

namespace MVCC.Cutoff.Client
open Reclaim

-- Two readers keep id 9 alive. The iterator must skip 1, 4, 6, 7,
-- then accept 9 even though it does not appear in the work set.
def w : Window := ⟨7, 12, [9, 4, 12, 6, 9, 1], [12, 11, 9, 8], [11, 8]⟩

theorem bounds :
    keys w.pins = [1, 4, 6, 7, 9, 12] ∧ query w (.durable 15) = some 2 ∧
    query w (.deferred 15) = some 10 ∧ lower w 10 = 8 ∧
    query { w with refs := [1, 4, 6] } (.deferred 15) = some 15 ∧
    query { w with refs := [] } (.after 5) = some 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end MVCC.Cutoff.Client
