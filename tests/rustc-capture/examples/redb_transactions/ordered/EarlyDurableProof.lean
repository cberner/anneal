-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyDurableExit

namespace MVCC.EarlyTurns.Durable
open Flow TypedCalls ReturnCode MirView TypedSteps WorkerLoop MirEvidenceCommitMir

variable {s : MirView.State} {jobs : List Event}

theorem afterLock (e r) (atSite : e = Early.oldest ∨ e = .sweep)
    (head : storing (e.path r) jobs s) : failed jobs r e s := by
  have ds : e.path r = 0 :: 0 :: (e.path r).drop 2 := by
    rcases atSite with rfl | rfl <;> rfl
  rw [ds] at head
  have out := pass e r atSite (header head)
  unfold later at out
  rw [List.append_assoc jobs] at out
  rcases atSite with rfl | rfl <;> exact out.before (count _ s 10)

theorem afterScan (e r) (atSite : e = Early.allocated ∨ e = .system ∨ e = .delete)
    (head : storing (e.path r) jobs s) : failed jobs r e s := by
  have ds : e.path r = 0 :: 0 :: 0 :: 0 :: (e.path r).drop 4 := by
    rcases atSite with rfl | rfl | rfl <;> rfl
  rw [ds] at head
  have out := save e r atSite (sweptData (header head))
  unfold later at out
  rw [List.append_assoc, List.append_assoc jobs] at out
  rcases atSite with rfl | rfl | rfl <;> exact out.before (count _ s 24)

theorem afterDelete (e r) (atSite : e = Early.repair ∨ e = .checksum)
    (possible : e.possible r = true)
    (head : storing (e.path r) jobs s) : failed jobs r e s := by
  have ds : e.path r = 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: (e.path r).drop 7 := by
    rcases atSite with rfl | rfl <;> rfl
  rw [ds] at head
  have out := repair e r atSite possible (erase (sweptData (header head)))
  unfold later at out
  rw [List.append_assoc, List.append_assoc, List.append_assoc jobs] at out
  rcases atSite with rfl | rfl <;> cases r <;> exact out.before (count _ s 41)

theorem failedAt (e : Early) (r : Repair) (mode : e.mode = .immediate)
    (possible : e.possible r = true) (head : storing (e.path r) jobs s) :
    failed jobs r e s := by
  cases e with
  | data => exact first _ _ (.inl rfl) head
  | hold => exact first _ _ (.inr rfl) head
  | oldest => exact afterLock _ _ (.inl rfl) head
  | sweep => exact afterLock _ _ (.inr rfl) head
  | allocated => exact afterScan _ _ (.inl rfl) head
  | system => exact afterScan _ _ (.inr (.inl rfl)) head
  | delete => exact afterScan _ _ (.inr (.inr rfl)) head
  | repair => exact afterDelete _ _ (.inl rfl) possible head
  | checksum => exact afterDelete _ _ (.inr rfl) possible head
  | _ => cases mode

theorem running (e : Early) (r : Repair) (mode : e.mode = .immediate)
    (possible : e.possible r = true) (n : Nat)
    (head : storing (repeatBefore [1, 0] n (e.path r)) jobs s) :
    Ends body_durableCommit watch s (seen e)
      (jobs ++ repeatBefore previous n (entering r e ++ (failure e).stop)) := by
  induction n generalizing jobs s with
  | zero => exact failedAt e r mode possible head
  | succ n ih =>
    have out := ih (stored head)
    rw [List.append_assoc jobs] at out
    exact out.before (count _ s 8)

theorem execution (n r) (e : Early) (mode : e.mode = .immediate)
    (possible : e.possible r = true) :
    Ends (body e.mode) watch (entry 0 (path n r e)) (seen e) (calls n r e) := by
  let ds := repeatBefore [1, 0] n (e.path r)
  have out := (running e r mode possible n (started ds)).before
    (count _ (entry 0 ds) 4)
  cases e <;> first | exact out | cases mode

end MVCC.EarlyTurns.Durable
