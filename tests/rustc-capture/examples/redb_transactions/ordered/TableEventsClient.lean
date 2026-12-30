-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableEvents
import WorldProof

namespace MVCC.TableEvents.Client
open Reclaim Isolation PublicMap TableBytes

-- Inserting a descriptor without a root is different from removing
-- the entry. Neither operation requires a table data page.
theorem create {f : File} {h j : Work} {x y : MemoryOps.State} {r : Root}
    {e : TableCaller.Edit} {result v} (step : Installed f h x r e result v j y)
    (key : e.key = f.name) (old : result.old = none) (bytes : TableBytes.Law)
    (emptyTable : e.value = some (decode empty)) :
    (api f).resolve h.disk.arena.store r = none ∧
    (api f).resolve j.disk.arena.store result.table = some none := by
  have pair := step.directory key
  rw [old, emptyTable] at pair
  refine ⟨pair.1, pair.2.trans ?_⟩
  change read (encode (decode empty)) = some none
  rw [bytes.2.1, bytes.2.2.2.2.1]

-- A table built from an empty root can have no inherited pages.
theorem first {f : File} {h j : Work} {x y : MemoryOps.State}
    {e : TableCaller.Edit} {result v} (step : Installed f h x none e result v j y)
    {p : Nat} (live : Reach (TreeStorage.children f.format) j.disk.arena.store
      (seed result.table) p) : p ∈ j.ledger.members := by
  cases step.lineage p live with
  | inl own => exact own
  | inr held =>
    exact False.elim (Isolation.vacant held.1)

end MVCC.TableEvents.Client
