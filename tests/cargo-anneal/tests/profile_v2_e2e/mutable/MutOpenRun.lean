-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutSample

namespace MutCursor
open Spec
open Scan (Data ok absent present)

variable {root pos mid dest right left next prev : Data} {desc : Bool}
variable {first second one two last : List Event} {xs : List Entry}

def stored (root pos : Data) (desc : Bool) (next prev : Data) (xs : List Entry) : State :=
  ⟨root, pos, present (box (contentsOf desc next prev (buffer xs) 0)), absent, false⟩

theorem record_keys
    (go : Body .right (clean root pos) [] (ok right) (clean root mid) first)
    (save : Copy right next one)
    (back : Body .left (clean root mid) [] (ok left) (clean root dest) second)
    (keep : Copy left prev two) (extra : Fill desc dest xs last) :
    Body .openRun (clean root pos) [direction desc] accepted
      (stored root dest desc next prev xs) (first ++ one ++ (second ++ two ++ last)) := by
  intro rest
  simp only [List.append_assoc]
  refine .call (go _) rfl ?_
  cases save
  case' empty => refine .call (back _) rfl ?_
  case' key g e => refine .call (copy_key g e _) rfl (.call (back _) rfl ?_)
  all_goals
    cases keep
    case' key g e => refine .call (copy_key g e _) rfl ?_
  all_goals
    cases extra with
    | descending | empty => exact .done rfl
    | copy =>
      exact .event rfl (.event rfl (.event rfl (.event rfl (.event rfl (.done rfl)))))

theorem right_error (desc : Bool) {e : Error}
    (fail : Body .right (clean root pos) [] e.result (clean root dest) first) :
    Body .openRun (clean root pos) [direction desc] e.result
      (clean root dest) first := by
  intro rest
  cases desc <;> exact .call (fail rest) rfl (.done rfl)

theorem left_error (desc : Bool) {e : Error}
    (go : Body .right (clean root pos) [] (ok right) (clean root mid) first)
    (save : Copy right next one)
    (fail : Body .left (clean root mid) [] e.result (clean root dest) second) :
    Body .openRun (clean root pos) [direction desc] e.result
      (clean root dest) (first ++ one ++ second) := by
  intro rest
  simp only [List.append_assoc]
  cases desc <;> cases save with
  | empty => exact .call (go _) rfl (.call (fail rest) rfl (.done rfl))
  | key g e => exact .call (go _) rfl (.call (copy_key g e _) rfl
      (.call (fail rest) rfl (.done rfl)))

end MutCursor
