-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SavedAbort

namespace MVCC.SavedAbort.Client
open CancelImage RollbackOps

theorem untouched {a : UndoLayout.File} {j t} {q : UndoImage.Request} (fail : q.io = true)
    (result : Final a j q t) : t = discard j.alloc := by
  rwa [Final, ite_eq_left fail] at result

theorem lostTail {a : UndoLayout.File} {j t} {q : UndoImage.Request} (clear : q.io = false)
    (shrink : q.change = some false) (result : Final a j q t)
    {r i} (cut : ¬SavedSpace.inside a.format a.saved r i) :
    ¬FileSpace.unused t.free r i := by
  rw [Final, clear, shrink] at result
  exact fun remain => cut (((result.2 r i).mp remain).2)

-- A failure here can follow every free, but none of the
-- just-returned extents has disappeared in a resize.
theorem released {a : UndoLayout.File} {j t} {q : UndoImage.Request} (clear : q.io = false)
    (error : q.change = some true) (result : Final a j q t)
    {p r i} (took : p ∈ j.order) (point : contains (Pages.page p) r i) :
    FileSpace.unused t.free r i := by
  rw [Final, clear, error] at result
  exact (result r i).mpr (.inr ⟨p, took, point⟩)

end MVCC.SavedAbort.Client
