-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveTable

namespace MVCC.MoveTable.Client
open PublicMap TableBytes

-- A request under an unmapped ancestor must have no effect on
-- the root, even if a descendant has a valid reservation.
theorem unchanged {a : Input} {t : Spec.View} (root : a.view = some t)
    (miss : a.requests t.root = none) :
    after a = before a ∧ destination a = none := by
  rw [after, before, destination, root, Option.map_some, Option.map_some,
    Option.bind_some, miss]
  exact ⟨rfl, rfl⟩

theorem checksum {a : Input} {t : Spec.View} {p : Spec.Page}
    (root : a.view = some t) (hit : a.requests t.root = some p) :
    after a = some (header p 999 t.rows.length) := by
  rw [after, root, Option.map_some, hit]

end MVCC.MoveTable.Client
