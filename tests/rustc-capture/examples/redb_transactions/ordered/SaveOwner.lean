-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveBatch
import SaveGuard
import SaveName

namespace MVCC.SaveOwner
open DeviceCall Reclaim ReaderCounts SaveGuard
open SaveBatch (active)

-- Start with both counters at zero and no reload. With all
-- allocations counted, the public key leads the local id by one.
def key {M} (p : Savepoint M) := p.name + 1

structure Transferred (name : Nat) : Prop where
  move : Valid transfer
  caller : Valid (persist name)
  same : ∀ M N (i : Invocation M State) (j : Invocation N State),
    Started transfer i → Started (persist name) j →
      (i.view.read i.input.after).frame.locals 1 = field (j.view.read j.input.after) ∧
      field (j.view.read j.input.after) = .guard 0

structure Drops (name : Nat) (b : Bool) : Prop where
  test : Valid (owns b)
  handle : Valid (SaveGuard.handle name b)
  guard : Valid (SaveGuard.guard b)
  paired : ∀ M N (i : Invocation M State) (j : Invocation N State) c,
    Started (SaveGuard.handle name b) i → Started (SaveGuard.guard c) j →
    field (i.view.read i.input.after) = .guard (Slots.bit c) →
      c = b ∧ (j.view.read j.input.after).events = if b then [.decrement] else []

def Dropped (x : GuardOps.State) (p : Savepoint PublicMap.Rows) :=
  let id := p.snap.id
  let r := x.db.readers
  let before := GuardOps.others x
  let after := GuardOps.others (x.savepoints (x.tracker.saves.drop p.name))
  Drops (key p) (!p.persistent) ∧
  (total r before id ≤ 18446744073709551615 →
    SaveBatch.Batch SaveBatch.Active (active r before id) (before.persistent id)
      (active r after id) (after.persistent id) (if p.persistent then 0 else 1) false)

structure At (x : GuardOps.State) : Prop where
  counts : SaveBatch.At x
  fresh : x.tracker.saves.next < 18446744073709551615 →
    SaveName.Assigned x.tracker.saves.next x.current.user.id ∧
    (x.tracker.saves.next + 1 < 18446744073709551615 →
      Transferred (x.tracker.saves.next + 1)) ∧
    ∀ p, p ∈ x.tracker.saves.live → key p ≠ x.tracker.saves.next + 1
  drop : ∀ p, p ∈ x.tracker.saves.live → Dropped x p

def Law :=
  ∀ x : GuardOps.State, x.tracker.saves.Ordered → At x

end MVCC.SaveOwner
