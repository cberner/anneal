-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderLive

namespace MVCC.ReaderLive.Client
open GuardOps PublicMap

theorem beginRead (law : Law) {f x service} (ready : PublicDriver.Ready f x service)
    {c} (vacant : RangeLog.Vacant c x.db.readers.next) :
    ∃ s, Bound x s (.build true) ∧ decode s = some (.build true) ∧
      PublicSnapshot.Acquisition f x service c := by
  obtain ⟨s, run⟩ := law.1 x (.build true) (.inr rfl)
  have done := law.2 _ _ _ _ _ ready run
  exact ⟨s, run, done.observed, done.success rfl c vacant⟩

theorem pageError (law : Law) {f x service} (ready : PublicDriver.Ready f x service)
    (root : x.current.user.root.isSome = true) :
    ∃ s, Bound x s (.build false) ∧
      execute x (.build false) = some (none, references x) ∧
      ¬Bound x s (.build true) := by
  obtain ⟨s, run⟩ := law.1 x (.build false) (.inl root)
  have done := law.2 _ _ _ _ _ ready run
  refine ⟨s, run, (done.failure (fun e => by cases e)).2, ?_⟩
  intro bad
  have success := (law.2 _ _ _ _ _ ready bad).observed
  cases done.observed.symm.trans success

-- A pending local version must select the secondary slot even if
-- the durable id is the only one still present in the tracker.
theorem secondary {x : State} {t ok} (pending : x.db.header.pending = true)
    (loaded : Loaded x t ok) : ¬TypedCalls.Uses MirEvidenceTxReadMir.body_latestSlot
      [0] t.latest := by
  intro stale
  have got := loaded.choose.2
  rw [pending] at got
  have bad : [1] = ([0] : List Nat) := got.symm.trans stale.2
  cases bad

theorem missingCleanup {x : State} {t} (loaded : Loaded x t false) : t.cleanup ≠ none := by
  intro absent
  have needed := loaded.cleanup
  rw [absent] at needed
  exact needed

end MVCC.ReaderLive.Client
