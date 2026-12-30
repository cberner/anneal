-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteDirectory

namespace MVCC.WriteDirectory.Client
open Reclaim Isolation PublicMap TreeStorage
open GuardOps (State)

theorem close (law : Law) {f : File} {x : State} {w : Draft Rows} {s r slot j t recorded}
    (ok : Valid (api f) x) (service : NativeDispatch.Usable (api f) x s)
    (dir : OrderedTrees.Directory f x.store w.version.user.root)
    (op : Call f x w s r slot j t recorded) (stage : w.pending = some none) :
    (api f).resolve j.disk.arena.store r = some none := by
  have data := (law _ _ _ _ _ _ _ _ _ ok service dir op).2
  have same := data.same
  rw [stage] at same
  obtain ⟨u, binding, eq⟩ := same
  rw [data.found, binding]
  cases u with
  | none => rfl
  | some _ => cases eq

end MVCC.WriteDirectory.Client
