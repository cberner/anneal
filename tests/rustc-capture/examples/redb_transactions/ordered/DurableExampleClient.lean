-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableExample

namespace MVCC.DurableExample.Client
open Isolation

-- The same error at the API does not identify the publication.
theorem contrast (law : Law) :
    ∃ (x y : World PublicMap.Rows), x.db.invalid = y.db.invalid ∧
      x.db.invalid = true ∧ x.now = 0 ∧ y.now = 1 ∧
      ∃ g t, x.owns 0 g t ∧ y.owns 0 g t := by
  obtain ⟨_, _, _, _, _, _, _, _, run⟩ := law
  obtain ⟨_, x, _, _, _, oldId, bad, left⟩ := run .disk
  obtain ⟨_, y, _, _, _, newId, late, right⟩ := run .later
  exact ⟨x, y, bad.trans late.symm, bad, oldId, newId, _, _, left.2, right.2⟩

end MVCC.DurableExample.Client
