-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardOps

namespace MVCC.GuardOps.Client
open Isolation PublicMap

theorem failedLock (law : Law) (f : File) (x : State) (ok : Valid (api f) x) :
    execute x (.early .lock) = some (none, references x) ∧
    Reading (api f) x (.failed .lock) x :=
  let step := (law f x ok).1 (.early .lock)
  ⟨step.1, step.2.1⟩

theorem vacant (law : Law) (f : File) (x : State) (ok : Valid (api f) x)
    (empty : x.current.user.root = none) :
    execute x (.build false) = some (some x.current.user, references x.acquire) := by
  have step := (law f x ok).1 (.build false)
  have kept : attempt x (.build false) = (.begin x.db.readers.next, x.acquire) := by
    rw [attempt, empty]
    rfl
  exact step.1.trans (by rw [kept]; rfl)

end MVCC.GuardOps.Client
