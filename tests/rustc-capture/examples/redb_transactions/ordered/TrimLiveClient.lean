-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimLive

namespace MVCC.TrimLive.Client
open Reclaim Isolation PublicMap TrimPolicy
open GuardOps (State)

-- A resize error before publication leaves the slots in place.
-- Replaying that error with the old layout must fail.
theorem original (law : Law) {f : File} {x y : State} {s a z l ps out} {b : Attempt}
    (ready : PublicDriver.Ready f x s) (tracked : DraftPages.Tracked f x)
    (error : b.route.error = some .resize) : ¬Legal f x s a z l l b ps y out := by
  intro legal
  have result := law _ _ _ _ _ _ _ _ _ _ _ ready tracked legal
  rcases (result.resize error).1 with less | ⟨_, less⟩ <;> exact Nat.lt_irrefl _ less

end MVCC.TrimLive.Client
