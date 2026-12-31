-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutReadSpec
import MutEnsure

namespace MutCursor
open Spec
open Scan (Data ok absent present unit flag)

variable {root pos next : Data} {d : Side} {log : List Event} {x : Scan.Focus}

-- Both peeks read the index on the chosen side. After a move, read
-- the opposite index in the new leaf position. This must identify the
-- same row, including at index zero.
theorem inverse (d : Side) (x : Scan.Focus) (has : d.has x) :
    Run .index [.shared (focus (d.shift x)), d.reverse.value] (.bits (d.slot x)) [] [] := by
  cases d
  · exact fun _ => .check (Nat.not_lt_of_ge (Nat.succ_pos _)) (.done rfl)
  · exact fun _ => .done rfl

def motion : Side → Method
  | .right => .stepNext
  | .left => .stepPrev

theorem move_one (has : d.has x) (fits : x.tip.len < 65536)
    (go : Body .ensure (clean root pos) [d.value] (ok (flag true))
      (clean root (position x)) log) :
    Body (motion d) (clean root pos) [] (ok (flag true))
      (clean root (position (d.shift x))) log := by
  have move := shift d x has fits
  intro rest
  cases d <;> exact .call (go _) rfl (.call (move rest) rfl (.done rfl))

theorem read_entry (has : d.has x) (fits : x.tip.len < 65536)
    (go : Body .ensure (clean root pos) [d.value] (ok (flag true))
      (clean root (position x)) log) (moving : Bool) (g : Scan.Guard) :
    Body (raw moving d) (clean root pos) [] (ok (present (ref g)))
      (clean root (position (useLeaf moving d x)))
      (log ++ [entryRef (useLeaf moving d x) (d.slot x) g]) := by
  intro rest
  rw [List.append_assoc]
  cases moving
  · have atSlot := index d x has
    cases d <;> exact .call (go _) rfl (.call (atSlot _) rfl (.event rfl (.done rfl)))
  · have move := move_one has fits go
    have atSlot := inverse d x has
    cases d <;> exact .call (move _) rfl (.call (atSlot _) rfl (.event rfl (.done rfl)))

inductive Stop : Data → Data → Prop where
  | endTree : Stop (ok (flag false)) (ok absent)
  | fault (e : Error) : Stop e.result e.result

theorem stopped {reply out} (stop : Stop reply out)
    (go : Body .ensure (clean root pos) [d.value] reply (clean root next) log)
    (moving : Bool) :
    Body (raw moving d) (clean root pos) [] out (clean root next) log := by
  cases moving
  · intro rest
    cases d <;> cases stop <;> exact .call (go rest) rfl (.done rfl)
  · have move : Body (motion d) (clean root pos) [] reply (clean root next) log := by
      intro rest
      cases d <;> cases stop <;> exact .call (go rest) rfl (.done rfl)
    intro rest
    cases d <;> cases stop <;> exact .call (move rest) rfl (.done rfl)

theorem no_run (root pos : Data) (reseek : Bool) :
    Body .flush (clean root pos) [flag reseek] accepted (clean root pos) [] :=
  fun rest => .call (check root pos absent rest) rfl (.done rfl)

theorem make_guards (g : Scan.Guard) :
    Run .guards [.tag 114 [], ref g] (guards g) [] [toGuards g] :=
  fun _ => .event rfl (.done rfl)

end MutCursor
