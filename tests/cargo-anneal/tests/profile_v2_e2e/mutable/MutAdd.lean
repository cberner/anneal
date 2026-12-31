-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPush
import MutPublic

namespace MutCursor
open Spec
open Scan (Data ok absent flag)

variable {d : Side} {s u t : State} {out : Data} {first log : List Event} {e : Entry}

theorem after_seek (d : Side)
    (ready : Inner .settle s [] accepted u first)
    (body : Body (writing (descending d)) u (loanArgs e) out t log) :
    Inner (add d) s (loanArgs e) out (t.stash u.pending) (first ++ log) := by
  intro rest
  rw [List.append_assoc]
  cases d with
  | left =>
    have call : Callback .beforeBody (.tag 105 (loanArgs e)) u out t log :=
      fun tail => .call (body tail) rfl (.done rfl)
    exact .call (ready _) rfl (.call (restore .before call rest) rfl (.done rfl))
  | right =>
    have call : Callback .afterBody (.tag 106 (loanArgs e)) u out t log :=
      fun tail => .call (body tail) rfl (.done rfl)
    exact .call (ready _) rfl (.call (restore .after call rest) rfl (.done rfl))

theorem add_denied {why : Error} (d : Side) (e : Entry)
    (ready : Inner .settle s [] why.result t first) :
    Inner (add d) s (loanArgs e) why.result t first := by
  intro rest
  cases d <;> exact .call (ready rest) rfl (.done rfl)

theorem add_success {b : Bool}
    (fits : invalid e.1.length e.2.length = none)
    (ready : Inner .settle s [] accepted u first)
    (body : Body (writing (descending d)) u (loanArgs e) (ok (flag b)) t log)
    (settled : u.pending = absent) (pending : t.pending = absent) :
    Public (insert d) s (insertArgs e) (if b then accepted else rejected) t false
      (checks e.1.length e.2.length ++ (first ++ log)) := by
  have ran := after_seek d ready body
  rw [settled, ← pending] at ran
  exact ((insertEntry d s e).2 fits t _).1 b ran

theorem add_failure {why : Error}
    (fits : invalid e.1.length e.2.length = none)
    (ready : Inner .settle s [] accepted u first)
    (body : Body (writing (descending d)) u (loanArgs e) why.result t log)
    (settled : u.pending = absent) (pending : t.pending = absent) :
    Public (insert d) s (insertArgs e) why.insert t true
      (checks e.1.length e.2.length ++ (first ++ log) ++ poisonLog t) := by
  have ran := after_seek d ready body
  rw [settled, ← pending] at ran
  exact ((insertEntry d s e).2 fits t _).2 why ran

end MutCursor
