-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionUpdated

namespace TransactionReplace
open Trusted.MirSemantics Update.Machine CallPause

-- Check the payload, returned root and publication on the original
-- caller. Both checkpoints keep the same caller for the last edge.
theorem suffix :
    checkWith task method init (fun x => tail test 3 1600 (linked task x) applied) =
      true := by
  redb_kernel_refl

theorem replaced : check = true := by
  obtain ⟨x, site, hit⟩ := Option.bind_eq_some_iff.mp located
  refine full (u := x) site ?_ suffix
  intro y step
  unfold reach at hit
  split at hit
  · rename_i depth
    rw [sameTrail]
    change ∃ path, test.trail (test.e.depth x) (4000 + 3200) x = some (y, path) ∧
      EditCheck.Worker.ascending test.posted (test.visible y) 0 path = true ∧
        linked task x path.getLast? = true
    rw [Nat.beq_eq.mp depth]
    apply composed (t := test) (d := 3) (n := 3200) (k := 4000)
      acquired (linked task) x y
    change (untilAt test 3 acquired 3200 x).bind
      (tail test 3 4000 (linked task x)) = some y
    rw [hit, Option.bind_some]
    have joined : (untilAt test 3 updated 2400 taken).bind
        (tail test 3 1600 (linked task x)) = some y := by
      change edit.bind (tail test 3 1600 (linked task x)) = some y
      rw [reached, Option.bind_some]
      exact step
    obtain ⟨path, run, sorted, last⟩ :=
      composed (t := test) (d := 3) (n := 2400) (k := 1600)
        updated (fun _ => linked task x) taken y joined
    change tail test 3 (1600 + 2400) (linked task x) taken = some y
    simp only [tail, run, sorted, last, Bool.and_self, ite_true]
  · cases hit

end TransactionReplace
