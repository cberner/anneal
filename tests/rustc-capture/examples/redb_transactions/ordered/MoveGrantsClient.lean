-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveGrants

namespace MVCC.MoveGrants.Client
open TableBytes

-- The destination cannot be an old page of this tree, even if the
-- page was allocated by this same transaction.
theorem rejectSelf {s : Store} {x : MemoryOps.State} {r : Requests}
    {ps : List Spec.Page} (held : Reserved s x r ps) {p : Spec.Page} (mem : p ∈ ps) :
    r p ≠ some p := fun eq => (held.target p mem p eq).2.2.2 mem

theorem distinct {s : Store} {x : MemoryOps.State} {r : Requests}
    {ps : List Spec.Page} (held : Reserved s x r ps) {p a : Spec.Page}
    (left : p ∈ ps) (right : a ∈ ps) (diff : p ≠ a)
    {q} (requested : r p = some q) : r a ≠ some q :=
  fun other => diff (held.distinct p a left right q requested other)

end MVCC.MoveGrants.Client
