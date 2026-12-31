-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutBasic

namespace MutCursor
open Spec
open Scan (Data ok absent present unit flag query)

def Body (m : Method) (s : State) (args : List Data) (out : Data)
    (t : State) (log : List Event) :=
  Run m (.mutable s.cursor :: args) out [t.cursor] log

def Callback (m : Method) (f : Data) (s : State) (out : Data)
    (t : State) (log : List Event) :=
  Run m [f, .mutable s.cursor] out [t.cursor] log

def State.stash (s : State) (v : Data) : State := { s with pending := v }

-- Instantiating with_cursor has to restore the changed state as well
-- as propagate the closure result. The deferred seek key lives outside
-- the loan and cannot be changed by the closure.
inductive Handler : Nat → Method → Prop where
  | lower : Handler 100 .lowerBody
  | upper : Handler 101 .upperBody
  | reseek : Handler 102 .reseek
  | apply : Handler 103 .applyBody
  | finish : Handler 104 .endBody
  | before : Handler 105 .beforeBody
  | after : Handler 106 .afterBody
  | peekNext : Handler 107 .inspectRight
  | peekPrev : Handler 108 .inspectLeft
  | next : Handler 109 .moveRight
  | prev : Handler 110 .moveLeft
  | removeNext : Handler 111 .deleteRight
  | removePrev : Handler 112 .deleteLeft

variable {s t : State} {out : Data} {log : List Event}

theorem restore {m n vs} (handler : Handler n m)
    (call : Callback m (.tag n vs) s out t log) :
    Inner .withCursor s [.tag n vs] out (t.stash s.pending) log := by
  have take : Run .intoState [t.cursor] t.saved [] [] := fun _ => .done rfl
  intro rest
  cases handler <;> exact .call (call rest) rfl (.call (take rest) rfl (.done rfl))

theorem applied (flush : Body .flush s [.bits 1] out t log) :
    Inner .applyRun s [] out (t.stash s.pending) log := by
  have cb : Callback .applyBody (.tag 103 []) s out t log :=
    fun rest => .call (flush rest) rfl (.done rfl)
  exact fun rest => .call (restore .apply cb rest) rfl (.done rfl)

theorem ended (flush : Body .flush s [.bits 0] out t log) :
    Inner .endRun s [] out (t.stash s.pending) log := by
  have cb : Callback .endBody (.tag 104 []) s out t log :=
    fun rest => .call (flush rest) rfl (.done rfl)
  exact fun rest => .call (restore .finish cb rest) rfl (.done rfl)

end MutCursor
