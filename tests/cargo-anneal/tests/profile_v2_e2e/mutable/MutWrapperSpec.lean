-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutStateSpec
import MutLinkSpec

namespace MutCursor
open Spec
open Scan (Data flag ok err query unit)

-- Use the same side for browsing and editing. A right insertion
-- (insert_after) leaves the new row as the next item at the gap.
inductive Side where
  | right
  | left

def peek : Side → Method
  | .right => .peekNext
  | .left => .peekPrev

def inspect : Side → Method
  | .right => .inspectNext
  | .left => .inspectPrev

def change (erase : Bool) (side : Side) : Method :=
  match erase, side with
  | false, .right => .next
  | false, .left => .prev
  | true, .right => .removeNext
  | true, .left => .removePrev

def act (erase : Bool) (side : Side) : Method :=
  match erase, side with
  | false, .right => .moveNext
  | false, .left => .movePrev
  | true, .right => .deleteNext
  | true, .left => .deletePrev

def insert : Side → Method
  | .right => .insertAfter
  | .left => .insertBefore

def add : Side → Method
  | .right => .addAfter
  | .left => .addBefore

def Inner (m : Method) (s : State) (args : List Data) (out : Data)
    (t : State) (log : List Event) :=
  Run m (.mutable s.inner :: args) out [t.inner] log

def insertArgs (e : Entry) := [Data.bytes e.1, Data.bytes e.2]
def loanArgs (e : Entry) := [query e.1, query e.2]

def poisonLog (s : State) : List Event := if s.poisoned then [poisonTx] else []

def Inspect :=
  ∀ d s t log,
    (∀ v, Inner (inspect d) s [] (ok v) t log →
      Public (peek d) s [] (ok v) t false log) ∧
    ∀ e : Error, Inner (inspect d) s [] e.result t log →
      Public (peek d) s [] e.result t true log

-- Movement and removal first apply the pending inserts. A failure
-- there prevents entering the requested method at all.
def Change :=
  ∀ b d s t log,
    ((∀ u next, Inner .applyRun s [] accepted u log →
      (∀ v, Inner (act b d) u [] (ok v) t next →
        Public (change b d) s [] (ok v) t false (log ++ next)) ∧
      ∀ e : Error, Inner (act b d) u [] e.result t next →
        Public (change b d) s [] e.result t true (log ++ next))) ∧
    ∀ e : Error, Inner .applyRun s [] e.result t log →
      Public (change b d) s [] e.result t true (log ++ poisonLog t)

-- Length validation runs before the inner operation. Only an error
-- from that operation latches. A false result reports UnorderedKey.
def Insert :=
  ∀ d s (e : Entry),
    let checked := checks e.1.length e.2.length
    (∀ why : Error, invalid e.1.length e.2.length = some why →
      Public (insert d) s (insertArgs e) why.insert s false checked) ∧
    (invalid e.1.length e.2.length = none → ∀ t log,
      (∀ b, Inner (add d) s (loanArgs e) (ok (flag b)) t log →
        Public (insert d) s (insertArgs e) (if b then accepted else rejected)
          t false (checked ++ log)) ∧
      ∀ why : Error, Inner (add d) s (loanArgs e) why.result t log →
        Public (insert d) s (insertArgs e) why.insert t true
          (checked ++ log ++ poisonLog t))

def Finish :=
  ∀ s failed t log,
    (Inner .endRun s [] accepted t log →
      Finished s failed accepted t (log ++ poisonLog t)) ∧
    ∀ e : Error, Inner .endRun s [] e.result t log →
      Finished s failed e.result t (log ++ [poisonTx])

structure Wrappers : Prop where
  code : Both
  unique : ∀ m args out changes log, Run m args out changes log →
    Returns m args out changes log
  lengths : Lengths
  blocked : ∀ s, Blocked s
  inspect : Inspect
  change : Change
  insert : Insert
  finish : Finish

end MutCursor
