-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StagedEdits

namespace MVCC.StagedEdits.Client
open Isolation Reclaim PublicMap
open GuardOps (State)

theorem stage (law : Law) {f : File} {x : State} {s : ServiceOps.State} {w : Draft Rows}
    {c : Change Rows} {j : Work} {t : MemoryOps.State} (ok : Valid (api f) x)
    (service : NativeDispatch.Usable (api f) x s) (live : x.active w)
    (op : Call f x s w c j t) :
    PhysicalDriver.Invoke (api f) x s (.client (.change c)) (x.edit w c j)
      { s with alloc := t } :=
  let step := (law f x s w ok service live).2 _ _ _ op
  .change live step.1 step.2

-- The pending root overrides even a nonempty committed table.
theorem pending (f : File) (x : State) (w : Draft Rows) (cleared : w.pending = some none) :
    current f x w = none := by
  rw [current, Api.effective, cleared]
  rfl

end MVCC.StagedEdits.Client
