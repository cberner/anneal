-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPushSpec
import MutAttach
import MutSeek

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

variable {i : Image} {h : Home} {desc : Bool} {xs : List Entry}
  {root pos start : Data} {t : State} {log first : List Event}

inductive InsertionReply : Data → Data → Prop where
  | done : InsertionReply accepted (ok (flag true))
  | error (why : Error) : InsertionReply why.result why.result

-- Starting a run, continuing a run, and changing direction reach
-- distinct paths. Only the last calls flush before opening.
theorem begin_run {out result} (reply : InsertionReply out result) (desc : Bool)
    (opened : Body .openRun (clean root pos) [direction desc] out t log) :
    Body .ensureRun (clean root pos) [direction desc] out t log := by
  intro rest
  cases reply <;> exact .call (opened rest) rfl (.done rfl)

theorem continue_run (i : Image) (h : Home) (desc : Bool) (xs : List Entry) :
    Body .ensureRun (h.cursor i desc xs) [direction desc] accepted
      (h.cursor i desc xs) [] := by
  intro rest
  cases desc <;> exact .done rfl

theorem reverse_run {out result r p startDir} (reply : InsertionReply out result) (diff : desc ≠ startDir)
    (flush : Body .flush (h.cursor i startDir xs) [.bits 1] accepted (clean r p) first)
    (opened : Body .openRun (clean r p) [direction desc] out t log) :
    Body .ensureRun (h.cursor i startDir xs) [direction desc] out t (first ++ log) := by
  intro rest
  rw [List.append_assoc]
  cases desc <;> cases startDir <;> cases reply <;>
    first | exact False.elim (diff rfl)
          | exact .call (flush _) rfl (.call (opened rest) rfl (.done rfl))

theorem reverse_error {startDir} {why : Error} (diff : desc ≠ startDir)
    (flush : Body .flush (h.cursor i startDir xs) [.bits 1] why.result t log) :
    Body .ensureRun (h.cursor i startDir xs) [direction desc] why.result t log := by
  intro rest
  cases desc <;> cases startDir <;>
    first | exact False.elim (diff rfl)
          | exact .call (flush rest) rfl (.done rfl)

theorem ensure_error {why : Error}
    (fail : Body .ensureRun ⟨root, pos, start, absent, false⟩ [direction desc] why.result t log)
    (e : Entry) :
    Body (writing desc) ⟨root, pos, start, absent, false⟩ (loanArgs e) why.result t log := by
  intro rest
  cases desc <;> exact .call (check root pos start _) rfl (.call (fail rest) rfl (.done rfl))

theorem refused
    (ensure : Body .ensureRun ⟨root, pos, start, absent, false⟩ [direction desc]
      accepted (h.cursor i desc xs) log) (e : Entry) :
    Body (writing desc) ⟨root, pos, start, absent, false⟩ (loanArgs e) (ok (flag false))
      (afterRefusal i h desc xs) (log ++ [compareEvent (h.live desc xs) e.1 true]) := by
  intro rest
  rw [List.append_assoc]
  cases desc <;> refine .call (check root pos start _) rfl (.call (ensure _) rfl
    (.event rfl ?_))
  all_goals cases xs with
    | nil => exact .yes rfl (.done rfl)
    | cons => exact .no (Nat.succ_ne_zero _) (.done rfl)

end MutCursor
