-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicSnapshot
import ReleaseLive
import DeferredLive

namespace MVCC.SnapshotExample
open Isolation PublicMap PublicIsolation PublicSnapshot
open GuardOps (State)
open RangeLog (blank)
open PublicDriver (Run Invoke)

def Tested (f : File) (x : State) (s : ServiceOps.State) :=
  ∃ log y t c table,
    Survives f x s log y t table x.current.user blank c ∧
    y.now = 1 ∧ table.kind = .table ∧
    Consult f x y t table c (.point [1]) (.point (some [])) ∧
    Consult f x y t table c (.point [2]) (.point none) ∧
    Consult f x y t table c (.scan .unbounded .unbounded false) (.rows [([1], []), ([3], [42])]) ∧
    Consult f x y t table c (.scan .unbounded .unbounded true) (.rows [([3], [42]), ([1], [])])

-- An actual one-page directory contains a descriptor for a normal
-- byte-slice table, with no data root. The table does open. Compare
-- the point and range calls to the absent binding in Late below.
def Cleared (f : File) :=
  ∃ x s log y table,
    PublicDriver.Ready f x s ∧ Acquisition f x s blank ∧
    bindingAt f x = some none ∧ x.current.user.data = [] ∧
    Survives f x s log y s table x.current.user blank blank ∧
    table.kind = .table ∧ QueryCalls.Opened f y.store x.current.user.root ∧
    Consult f x y s table blank (.point [1]) (.point none) ∧
    ∀ reverse, Consult f x y s table blank (.scan .unbounded .unbounded reverse) (.rows [])

def Released (f : File) (x : State) (s : ServiceOps.State) :=
  ∃ log y t c owner z d,
    Survives f x s log y t owner x.current.user blank c ∧
    y.now = 0 ∧ owner.kind = .value ∧ GuardOps.references y 0 = some 1 ∧
    Run f x.acquire s (log ++ [.client (.read (.drop 0 owner))]) z t blank d ∧
    GuardOps.references z 0 = none

-- Two live owners reached the same two rows using opposite ends.
-- Their positions were copied after the first yield.
def Cloned (f : File) (x : State) (s : ServiceOps.State) :=
  ∃ log y t c h k, ∃ p : RangeLog.Position,
    Survives f x s log y t k x.current.user blank c ∧ y.owns 0 h x.current.user ∧
    h.name ≠ k.name ∧ c 0 h.name = some p ∧ c 0 k.name = some p ∧
    p.kind = .ownedRange ∧ p.prior = [true, false] ∧
    p.items = [some ([3], [42]), some ([1], [])] ∧
    RangeLog.Followed f x.acquire 0 y k.name p

def Retry (f : File) (x : State) (s : ServiceOps.State) :=
  GuardOps.execute x (.build false) = some (none, GuardOps.references x) ∧
  Invoke f x s (.client (.read (.failed (.tree true)))) x s ∧
  ∃ log y t c table, Survives f x s log y t table x.current.user blank c ∧
    GuardOps.execute y (.build false) = some (none, GuardOps.references y) ∧
    Invoke f y t (.client (.read (.failed (.tree false)))) y t ∧
    GuardOps.references y 0 = some 1

def Late (f : File) :=
  ∃ pool bits log y t h, Start f pool bits ∧
    let x := World.empty ([] : Rows) pool
    Survives f x (PhysicalDriver.initial bits pool) log y t h x.current.user blank blank ∧
    y.now = 1 ∧ y.db.invalid = true ∧ GuardOps.references y 0 ≠ none ∧
    ∀ q a, ¬QueryCalls.Reply f y.store x.current.user.root q a

-- With one existing active reader the registration can reach the
-- header error or success. Its add-error record is a service fault
-- injection. The nested lock machine cannot return it in this state.
def Actual (a : DeferredLive.Input) : Outcome.Deferred → Prop
  | .register p => ∃ t, a.stack.pin = some t ∧
      (PinRun.Returned a.flush.batch.more 1 0 p t ↔ p ≠ .add)
  | _ => a.stack.pin = none

-- Keep the same owner and writer for a failed id lookup, both
-- registration errors and success. The conservative journal grows
-- in all four executions. Only success adds a physical ancestor.
def Counted (f : File) :=
  ∃ pool bits x s w b h,
    Start f pool bits ∧
    Run f (World.empty [] pool).acquire (PhysicalDriver.initial bits pool)
      [.client .start] x s blank blank ∧
    x.active w ∧ GuardOps.references x 0 = some 1 ∧
    ∀ r : Outcome.Deferred, r ≠ .io →
      ∃ a t, DeferredLive.Legal f x s a t ∧ a.flush.writer = w ∧ a.flush.batch = b ∧
        DeferredCalls.decode a.stack = some r ∧
        DeferredLive.RegistrationAt a x r ∧ Actual a r ∧
        let y := a.world x r
        let n := if (DeferredCalls.branch r).failed then 0 else 1
        y.now = 1 ∧ y.db.invalid = (DeferredCalls.branch r).failed ∧
        GuardOps.journal y 0 = some 2 ∧ GuardOps.references y 0 = some (n + 1) ∧
        ∃ z u, Invoke f y t (.client (.read (.drop 0 h))) z t ∧
          GuardOps.journal z 0 = some 1 ∧ GuardOps.references z 0 = ReaderCounts.present n ∧
          ReleaseLive.UsesAll u n 0 ∧ ReleaseLive.Freed u n 0

-- The pre-populated database is a separate, checked initial state.
-- The late-error continuation begins at the empty database.
def Law :=
  ∃ f x s, PublicDriver.Ready f x s ∧ Acquisition f x s blank ∧
    x.db.readers.next = 0 ∧ x.now = 0 ∧ Tested f x s ∧ Released f x s ∧
    Cloned f x s ∧ Retry f x s ∧ Late f ∧ Counted f ∧ Cleared f

end MVCC.SnapshotExample
