-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Unpersisted

namespace MVCC.Unpersisted.Client

-- A tracked data page and an untracked epilogue allocation. Remove
-- the last member of a transaction, retry the claim, then reuse the
-- former system page for data. It cannot be adopted a second time.
def data := extend clear 4 false [9] [9]
def both := extend data 5 true [2] []
def system := erase both 9
def reused := extend (erase system 2) 6 false [2] [2]

theorem exampleTrace :
    tracking both 9 = (true, true) ∧ (claim both 9).map Prod.fst = some true ∧
    system.byId 4 = [] ∧ system.allocation 9 = none ∧
    (claim system 9).map Prod.fst = some false ∧ system.post 2 = true ∧
    reused.allocation 2 = some 6 ∧ reused.post 2 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end MVCC.Unpersisted.Client
