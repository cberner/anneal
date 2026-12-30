-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturningCall

namespace MVCC.ReturningCall.Client
open GuardOps (State)

variable {f : PublicMap.File} {x y : State} {s t : ServiceOps.State}

-- Even if the corresponding public service is available, its
-- ordinary case cannot stand in for the actual begin or final drop.
theorem noBegin (j) : ¬Admitted f x s y t (.service (.read (.begin j))) :=
  fun h => h.1

theorem noDrop (j h) : ¬Admitted f x s y t (.service (.read (.drop j h))) :=
  fun e => e.1

theorem acquire (law : Law) (ready : LiveDriver.Ready f x s)
    {M N E : Type} {i : OpenImage.Calls M N E} {r}
    (h : Admitted f x s y t (.acquire i r)) :
    ∃ z, OpenImage.Returned f x s i (r.attempt x) z ∧
      LiveDriver.Checked f ⟨x, s, .acquire z (r.attempt x), y, t⟩ := by
  obtain ⟨_, _, ⟨z, rfl, result⟩, _, checked⟩ := law _ _ _ _ _ _ ready h
  exact ⟨z, result, checked⟩

end MVCC.ReturningCall.Client
