-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutHistorySpec

namespace MutCursor
open Spec
open Scan (absent)

variable {a : Profile}

-- After a failed read the header still names the installed image.
-- The cursor blocks retries. Close and drop have no work left.
structure Kept (a : Profile) (s : State) (j : Image) (rows : List Entry) : Prop where
  cursor : ∃ pos, s = clean j.root pos
  valid : Valid a j
  contents : j.rows = rows
  finish : Finished s true accepted s []

-- The insertion that triggered an eager flush may return an error
-- after the splice. Count its entry separately from the replies that
-- acknowledged edits. This describes the tree, with no claim about
-- retrying a read or committing the transaction.
def Extra (initial rows : List Entry) (replies : List Reply) (e : Entry) :=
  replay e.1 (lookup e.1 initial) replies = none ∧
  rows.length + tally Edit.removes replies =
    initial.length + tally Edit.adds replies + 1 ∧
  ∀ key, lookup key rows =
    if key = e.1 then some e.2 else replay key (lookup key initial) replies

def Recovered (initial : List Entry) (replies : List Reply) (last : Storage a)
    (i : Image) (s : State) (l r : List Entry) (req : Request) (t : State) :
    Recovery → Prop
  | .stored j none => Kept a t j (l ++ r) ∧ Exact initial j.rows replies
  | .stored j (some e) =>
    (∃ d, req = .insert d e) ∧ Kept a t j (l ++ e :: r) ∧ Extra initial j.rows replies e
  | .buffered =>
    req = .peek .right ∧ t = s ∧ t.run ≠ absent ∧ Finalizes last i s l r true ∧
    ∀ j, Closed last i s l r true j → Exact initial j.rows replies
  | .spliceFailed => t = lost t.root ∧ Finished t true prior.result t [poisonTx]
  | .popFailed =>
    (∃ d, req = .change true d) ∧ t = clean t.root absent ∧ Finished t true accepted t []

-- Apply this to the prefix in Session and the failed request in
-- Stopped. The recovery branch is fixed by the failed service trace.
def AfterError : Prop :=
  ∀ a i s l r plan j t u v replies, History a i s l r plan j t u v replies →
    Ready a j t u v → ∀ (z : Storage a) req why post log recovery,
    Failure z j t u v req why post log recovery → ∀ last : Storage a,
    Recovered (l ++ r) replies last j t u v req post recovery

end MutCursor
