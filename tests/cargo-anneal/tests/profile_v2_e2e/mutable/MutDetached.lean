-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPeekSpec
import MutDeleted
import ScanAdvance
import ScanSeekRun

namespace MutCursor
open Spec
open Scan (Data ok absent present)

-- Seeking before the original successor recovers the old split even
-- when the saved leaf ends at the gap. The scan must then return that
-- successor or name the fetch that failed.
theorem reread {a i l e r} (valid : Valid a i) (rows : i.rows = l ++ e :: r)
    (f : Fetch) :
    ∃ t, i.view = some t ∧
      ((∃ g log, Detached (a.world i.db f.allow) t.root e g log) ∨
       ∃ log, DetachedFault (a.world i.db f.allow) t.root e.1 f.error log) := by
  rcases i with ⟨db, h, _ | t⟩
  · have bad := congrArg List.length rows
    rw [List.length_append, List.length_cons, Nat.add_succ] at bad
    cases bad
  refine ⟨t, rfl, ?_⟩
  let w := a.world db f.allow
  have new : NewReader w t.root := Scan.new_cursor _
  have order : ordered a.cfg (l ++ e :: r) := rows ▸ valid.ordered
  have cut := InsertRun.Resume.before a.order order
  obtain ⟨u, v, x, actual, path, down⟩ :=
    Scan.seek (w := w) a.order (a.route _ _) valid.1 (.before e.1)
  obtain ⟨rfl, rfl⟩ := actual.unique cut (path.rows.symm.trans rows)
  have depth := Nat.le_of_lt (Point.height valid.1 valid.2)
  cases Scan.seek_to down (path.length ▸ depth) [] [] absent false with
  | inr fault =>
    obtain ⟨_, _, _, fail, trace⟩ := fault
    exact .inr ⟨_, .seek new fail trace⟩
  | inl found =>
    obtain ⟨past, seek⟩ := found
    cases Scan.next (w := w) a.order (a.route _ _) depth path past with
    | inl stop => cases stop.1
    | inr hit =>
      obtain ⟨_, _, _, _, eq, _, backed, step⟩ := hit
      cases eq
      cases step with
      | inl ok =>
        obtain ⟨_, trace⟩ := ok
        exact .inl ⟨_, _, .found new seek trace backed⟩
      | inr fault =>
        obtain ⟨_, _, _, fail, trace⟩ := fault
        exact .inr ⟨_, .next new seek fail trace⟩

end MutCursor
