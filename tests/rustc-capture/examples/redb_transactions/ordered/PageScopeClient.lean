-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageScope

namespace MVCC.PageScope.Client

-- A stale page from another tree cannot be the source, even with
-- a valid physical mapping and the same row bytes.
theorem outside (law : Law) {c s r h tree} (held : TreeStorage.Holds c s r h tree)
    {p : Spec.Page} (other : p ∉ pages tree) :
    cache s tree p = none := by
  cases found : cache s tree p with
  | none => rfl
  | some _ =>
    have hit : cache s tree p ≠ none := by rw [found]; intro bad; cases bad
    exact False.elim (other (((law c s r h tree held).2.2.2.1 p).mp hit))

theorem empty (s : Store) (p : Spec.Page) : cache s none p = none := rfl

end MVCC.PageScope.Client
