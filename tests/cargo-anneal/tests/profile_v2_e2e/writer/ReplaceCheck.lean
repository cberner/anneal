-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplaceCut
import ReplaceSuffix

namespace Replace
open Trusted.MirSemantics Update.Machine CallPause

-- This is the same check as on a small caller. The split witnesses
-- disappear from both the proposition and the production theorem.
theorem checkedPlan : check = true := by
  obtain ⟨x, site, hit⟩ := Option.bind_eq_some_iff.mp point
  refine full (u := x) ?_ ?_ suffix
  · exact located.trans site
  intro y step
  unfold reach at hit
  split at hit
  · rename_i depth
    rw [sameTrail]
    change ∃ path, test.trail (test.e.depth x) (3600 + 2440) x = some (y, path) ∧
      EditCheck.Worker.ascending test.posted (test.visible y) 0 path = true ∧
        linked task x path.getLast? = true
    rw [Nat.beq_eq.mp depth]
    apply composed (t := test) (d := 3) (n := 2440) (k := 3600) acquired (linked task) x y
    change (untilAt test 3 acquired 2440 x).bind (tail test 3 3600 (linked task x)) = some y
    rw [hit, Option.bind_some]
    exact step
  · cases hit

end Replace
