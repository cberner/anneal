-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyDurable

namespace MVCC.EarlyTurns.Durable
open Flow TypedCalls ReturnCode MirView TypedSteps WorkerLoop MirEvidenceCommitMir

variable {s : MirView.State} {jobs : List Event}

def later (n : Nat) (jobs : List Event) (r : Repair) (e : Early) (s : MirView.State) :=
  Ends body_durableCommit watch s (seen e)
    (jobs ++ ((entering r e).drop n ++ (failure e).stop))

theorem pass (e r) (atSite : e = Early.oldest ∨ e = .sweep)
    (head : holding ((e.path r).drop 2) jobs s) : later 2 jobs r e s := by
  cases s with
  | next pc env rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    unfold later
    rcases atSite with rfl | rfl
    · exact halted .oldest 14 rfl rfl (same.more rfl) (past.more rfl)
    · exact halted .sweep 19 rfl rfl (same.more rfl) (past.more rfl)
  | _ => cases head

theorem save (e r) (atSite : e = Early.allocated ∨ e = .system ∨ e = .delete)
    (head : allocating ((e.path r).drop 4) jobs s) : later 5 jobs r e s := by
  cases s with
  | next pc env rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    unfold later
    rcases atSite with rfl | rfl | rfl
    · exact halted .allocated 9 rfl rfl (same.more rfl) (past.more rfl)
    · exact halted .system 23 rfl rfl (same.more rfl) (past.more rfl)
    · exact halted .delete 28 rfl rfl (same.more rfl) (past.more rfl)
  | _ => cases head

theorem repair (e r) (atSite : e = Early.repair ∨ e = .checksum)
    (possible : e.possible r = true)
    (head : repairing ((e.path r).drop 7) jobs s) : later 8 jobs r e s := by
  cases s with
  | next pc env rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    unfold later
    rcases atSite with rfl | rfl
    · cases r with
      | enabled => exact halted .repair 19 rfl rfl (same.more rfl) (past.more rfl)
      | _ => cases possible
    · cases r with
      | off => exact halted .checksum 17 rfl rfl (same.more rfl) (past.more rfl)
      | blocked => exact halted .checksum 21 rfl rfl (same.more rfl) (past.more rfl)
      | enabled => exact halted .checksum 24 rfl rfl (same.more rfl) (past.more rfl)
  | _ => cases head

end MVCC.EarlyTurns.Durable
