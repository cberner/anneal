-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicMap
import ReaderOpen

namespace MVCC.GuardOps
open Isolation PublicMap

abbrev State := World Rows

-- Publication and pin acquisition are separate calls. A failure in
-- between leaves the conservative pending list one element longer
-- than the tracker map. No later writer can start after invalidation.
def physical (x : State) :=
  { x.tracker with pending :=
      if x.db.invalid && x.missedPin then x.tracker.pending.tail else x.tracker.pending }

def others (x : State) :=
  LivePins.other x.tracker.saves x.window.durable (physical x).pending

def references (x : State) := ReaderCounts.live x.db.readers (others x)

def journal (x : State) :=
  LivePins.refs x.db.readers x.tracker.saves x.window.durable x.tracker.pending

structure Accounting (x : State) : Prop where
  counts : ∀ id, id ∈ Cutoff.keys ((physical x).window x.db).pins ↔ references x id ≠ none
  conservative : ∀ id, id ∈ Cutoff.keys x.window.pins ↔ journal x id ≠ none
  healthy : x.db.invalid = false → references x = journal x
  held : ∀ id, id ∈ x.window.refs → references x id ≠ none

-- Inputs end at the fallible call. In particular failure to read the
-- directory page makes no difference if the database has no root.
inductive Attempt where
  | early (fault : ReaderOpen.Fault)
  | build (pageOK : Bool)

def execute (x : State) : Attempt → Option (ReaderOpen.Result Rows)
  | .early why => ReaderOpen.early x.db.header (references x) why
  | .build ok => ReaderOpen.beginRead x.db.header (others x) (references x) ok

def attempt (x : State) : Attempt → Access × State
  | .early .lock => (.failed .lock, x)
  | .early _ => (.failed .beforePin, x)
  | .build ok =>
    if x.current.user.root.isSome && !ok then
      let n := ReaderCounts.total x.db.readers (others x) x.now
      (.failed (.tree (n == (others x).persistent x.now)), x)
    else (.begin x.db.readers.next, x.acquire)

def result (x : State) (op : Access) (y : State) : ReaderOpen.Result Rows :=
  (match op with | .begin _ => some x.current.user | _ => none, references y)

-- A release acts on the whole registration. The tracker also counts
-- other readers of that id, savepoints and pending-commit ancestors.
def Effect (x : State) (op : Access) (y : State) :=
  let r := x.db.readers
  let p := others x
  match op with
  | .begin i =>
    i = r.next ∧ y = x.acquire ∧ ReaderCounts.Acquires r p x.current.user ∧
    Readers.Acquired r y.db.readers x.current.user
  | .failed _ | .reject | .answer .. => y = x ∧ references y = references x
  | .attach i parent child =>
    ∃ g, r.active i = some g ∧ parent ∈ g.users ∧ y = x.readers (r.attach i g child.kind) ∧
      ReaderCounts.Shares r p i g child.kind ∧
      ReaderOwners.created child.kind = some (Readers.strong [child]) ∧
      references y = references x
  | .owned i parent action =>
    ∃ g, r.active i = some g ∧ parent ∈ g.users ∧
      Readers.Delivered r i g action.output ∧ y = x.collect i g action.output ∧
      ReaderOwners.produced action.output =
        some (Readers.strong (Readers.results r.next action.output.kinds)) ∧
      references y = references x
  | .drop i h =>
    ∃ g, r.active i = some g ∧ h ∈ g.users ∧ ReaderCounts.Releases r p i g h ∧
      y = x.readers (r.release i g h) ∧
      ReaderCounts.drop p (references x) g h = some (references y)

def Law :=
  ∀ f x, Valid (api f) x →
    (∀ a, let pair := attempt x a
      execute x a = some (result x pair.1 pair.2) ∧
      Reading (api f) x pair.1 pair.2 ∧ Effect x pair.1 pair.2) ∧
    (∀ op y, Reading (api f) x op y → Effect x op y) ∧
    Accounting x

end MVCC.GuardOps
