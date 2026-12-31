-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutSwitch
import MutCompare

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

variable {a : Profile} {i : Image} {h : Home} {desc : Bool} {xs : List Entry}
  {root pos start : Data} {t : State} {log first : List Event} {e : Entry}

-- Expose the physical payload expected immediately after the push.
-- Both directions append bytes. Only insert_before rewrites the
-- previous key and appends the new pair at the back of the deque.
def pushed (s : InsertRun.State) (e : Entry) :=
  let prev := if s.descending then keyCopy s.before.getLast? else present (.vector e.1)
  let xs := s.buffer.map pair
  let ys := if s.descending then pair e :: xs else xs ++ [pair e]
  let buf := Data.fields [.bits (size s.buffer + (e.1.length + e.2.length)), .fields ys]
  contentsOf s.descending (keyCopy s.right.head?) prev buf (s.pending.length + 1)

theorem pushed_eq (s : InsertRun.State) (e : Entry) :
    payload (s.push e) = pushed s e := by
  unfold payload pushed buffer
  rw [additional]
  rcases s with ⟨_ | _, earlier, left, xs, right⟩ <;>
    simp [InsertRun.State.push, InsertRun.State.buffer, InsertRun.State.before,
      List.append_assoc, List.getLast?_append, keyCopy]

inductive Ending (s : State) (n : Nat) : Data → State → List Event → Prop where
  | keep (fits : n < threshold) : Ending s n (ok (flag true)) s []
  | flush {out reply next log} (full : threshold ≤ n)
      (result : InsertionReply out reply) (ran : Body .flush s [.bits 1] out next log) :
    Ending s n reply next log

theorem pushed_body {out}
    (ensure : Body .ensureRun ⟨root, pos, start, absent, false⟩ [direction desc]
      accepted (h.cursor i desc xs) first)
    (room : xs.length + 1 < 2 ^ 64)
    (endRun : Ending (h.cursor i desc (extendRun desc xs e))
      (size (h.live desc (extendRun desc xs e)).buffer) out t log) :
    Body (writing desc) ⟨root, pos, start, absent, false⟩ (loanArgs e) out t
      (first ++ compareEvent (h.live desc xs) e.1 false :: log) := by
  unfold Home.cursor running at endRun
  rw [Home.pushed, pushed_eq, additional] at endRun
  intro rest
  rw [List.append_assoc]
  cases desc <;> refine .call (check root pos start _) rfl (.call (ensure _) rfl
    (.event rfl (.check (Nat.not_le_of_gt room) ?_)))
  all_goals cases endRun with
    | keep fits => exact .no (Nat.not_le_of_gt fits) (.done rfl)
    | flush full result ran =>
      cases result <;> exact .yes full (.call (ran rest) rfl (.done rfl))

end MutCursor
