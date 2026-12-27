-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Lifetime
import Gates
import Outcome

namespace MVCC.Isolation
open Reclaim

variable {M : Type}

-- Every state reached by a legal history is a possible call site.
-- Include both header roots as well as older guards and savepoints.
def Protects (x : World M) (s : Snapshot M) :=
  s = x.current.user ∨ s = x.base.user ∨ x.holds s

-- Use the registry, header, heap, scan window and allocator of this
-- state together. In particular a grant can follow *any prefix* of
-- a permitted drain and still cannot overlap the retained version.
def Permissions (a : Api M) (x : World M) (s : Snapshot M) :=
  let scope := a.config.scope x.db.clock (userView s)
  Result a x.store s.root s.data ∧
  Gates.Decisions scope x.work.heap ∧ Gates.Routing scope x.work.heap ∧
  Gates.Deletion scope x.work.heap ∧
  ∀ method freed d, Drain x.window method x.disk freed d →
    Unchanged a.config.links x.disk d (userView s) ∧
    (∀ p, p ∈ freed → Pages.Clear a.config.links (seed s.root) x.store p) ∧
    ∀ p rest, Buddy.Grant d.arena p rest →
      Pages.Fresh d.arena.store p ∧ Pages.Clear a.config.links (seed s.root) x.store p

def Guard (a : Api M) (x y : World M) (r : Log M) : Access → Prop
  | .begin i =>
    i = x.db.readers.next ∧
    Readers.acquire x.db.readers x.db.header = some y.db.readers ∧
    Readers.Acquired x.db.readers y.db.readers r.visible
  | .failed why => y = x ∧ ∀ n, Readers.failedCount n why = some n
  | .attach i parent child =>
    ∃ g, x.db.readers.active i = some g ∧ parent ∈ g.users ∧
      a.admits x.store g.snap.root child.kind ∧ child.name = x.db.readers.next ∧
      Readers.Attached x.db.readers y.db.readers i g child.kind
  | .owned i parent action =>
    ∃ g, x.db.readers.active i = some g ∧ parent ∈ g.users ∧
      parent.kind = action.parent ∧ parent.kind.role = action.output.parent ∧
      (∀ k, k ∈ action.output.kinds → ¬dependent parent.kind k) ∧
      x.db.readers.receive i g action.output = some y.db.readers ∧
      Readers.Collected x.db.readers y.db.readers i g action.output.kinds
  | .drop i h =>
    ∃ g, x.db.readers.active i = some g ∧ h ∈ g.users ∧
      Readers.Released x.db.readers y.db.readers i g h
  | .answer i h _ _ => y = x ∧ ∃ s, x.owns i h s ∧ r.born i = some s
  | .reject => y = x

-- inc is instantiated by BehaviorV2 for TransactionId::next in the
-- *same selected unit*. Bind that result to the actual private id,
-- and any epilogue increment to the clock after publication.
abbrev Increment := Nat → Nat → Prop

-- Realized checks compatibility with a controller path for every
-- outcome in the broader safety relation. To select the actual path
-- from service inputs use Driver.Law.
def Completion (inc : Increment) (x y : World M) (w : Draft M) (e : Writers.End) :=
  (∀ err shrink two shrunk, (shrunk = true → shrink.isSome = true) →
    Writers.runMemory x.db.header w err shrink two shrunk e = some y.db.header) ∧
  Outcome.Realized x.db y.db w e x.changed ∧ Returned y w e ∧ Writers.Transition x.db w e ∧
  ∀ system failed, e = .epilogue system failed → inc w.version.user.id y.db.clock

def Checked (inc : Increment) (a : Api M) (x y : World M) (r : Log M) :
    Event M → Prop
  | .read op => Guard a x y r op
  | .start =>
    ∃ w, y.active w ∧ Writers.readDraft x.db = some w ∧
      inc (max x.db.clock x.now) w.version.user.id
  | .inspect id q v =>
    y = x.opened ∧ ∃ w, x.active w ∧ w.version.user.id = id ∧
      a.inspect x.store w q v ∧ r.pending =
        some (w.version.user.data, a.table.lookup w.version.user.data)
  | .admin => y.db.header = x.db.header ∧ SameWriter x y
  | .change c =>
    Private a x c y ∧ Readers.acquire y.db.readers y.db.header =
      some (x.db.readers.install r.visible)
  | .finish w e => Completion inc x y w e

-- A completed writer can leave a live slot behind. These operations
-- cannot finalize the slot on behalf of a forgotten guard. An open
-- leaked table also prevents reaching either publication call.
def Retained (db : Database M) :=
  db.leak ≠ .clear ∧ Writers.occupied db = true ∧ Writers.trySlot db = some false ∧
    ¬Writers.canStart db

def SlotLaw :=
  ∀ M (a : Api M) x es y, Laws a → Valid a x → History a x es y →
    (x.db.leak ≠ .clear → Retained y.db) ∧
    (∀ w, y.active w → ∀ table, Retained (y.forget table).db) ∧
    (y.db.leak = .openTable → ∀ w e z, Exit a y w e z → Writers.writes e = false)

-- The downgrade is a setter, before the commit call. This rejection
-- leaves the same writer available for a later abort or eligible commit.
def Refusal (a : Api M) (x : World M) (es : List (Event M)) (y : World M) :=
  ∀ w, y.active w → y.changed = true →
    CommitCode.touched y.tracker.saves.created y.tracker.saves.deleted = some true ∧
    CommitCode.configured y.changed .deferred = none ∧
    History a x (es ++ [.read .reject]) y ∧
    ∀ u z, ¬Exit a y u (.before .deferred) z ∧
      ∀ failed, ¬Exit a y u (.installed .deferred failed) z

def BoundaryLaw (inc : Increment) :=
  ∀ M (a : Api M) x es y, Laws a → Valid a x → History a x es y →
    let r := replay a x es
    (∀ s, Protects y s → Permissions a y s) ∧ Refusal a x es y ∧
    ∀ e z, Step a y e z →
      Checked inc a y z r e ∧ Log.agrees a r e ∧
        Reflects a z (Log.record a.table r e)

end MVCC.Isolation
