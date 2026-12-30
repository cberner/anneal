-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageHistoryClient

namespace MVCC.PageHistory
open PageEvents
open Update.Descent.Versioned (Returned)

theorem valid (base : Spec.Store) (start log : PageEvents.Version) :
    (history start log).Valid (backend base) := by
  intro n p out atN
  change (log.map fun d => (d.target, d.image))[n]? = some (p, out) at atN
  rw [List.getElem?_map] at atN
  cases read : log[n]? with
  | none => rw [read] at atN; cases atN
  | some d =>
    cases d with
    | mk page image =>
      rw [read] at atN
      cases Option.some.inj atN
      change start ++ log.take (n + 1) = (start ++ log.take n) ++ [⟨page, image⟩]
      rw [List.take_add_one, read, List.append_assoc]
      rfl

theorem law : Law := by
  refine ⟨valid, ?_⟩
  intro base c q start held result
  obtain ⟨⟨_, bound, checks⟩, same⟩ := result
  change q.requests.length ≤ ((suffix start held).map
    (fun d => (d.target, d.image))).length at bound
  rw [List.length_map] at bound
  change held = start ++ (suffix start held).take q.requests.length at same
  have count := congrArg List.length same
  rw [List.length_append, List.length_take, Nat.min_eq_left bound] at count
  have length : (suffix start held).length = q.requests.length := by
    rw [suffix, List.length_drop, count, Nat.add_sub_cancel_left]
  rw [← length, List.take_length] at same
  have total : (record start held).writes.length = q.requests.length := by
    rw [record, history, List.length_map]
    exact length
  rw [Nat.sub_zero, List.drop_zero, ← total, List.take_length] at checks
  exact ⟨same, length, checks⟩

end MVCC.PageHistory
