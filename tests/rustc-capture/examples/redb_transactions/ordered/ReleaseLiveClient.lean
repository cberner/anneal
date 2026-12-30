-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReleaseLive

namespace MVCC.ReleaseLive.Client
open Isolation PublicMap GuardOps

theorem shared (checked : Law) {f : File} {x : State} {s i g h}
    (ready : PublicDriver.Ready f x s) (atI : x.db.readers.active i = some g)
    (mem : h ∈ g.users) (more : (Readers.rest g h).isEmpty = false) :
    ReaderCounts.dropOwners g h = 0 ∧ references x = references (released x i g h) := by
  have trace := (checked f x s i g h ready atI mem).1
  rw [Traces, more] at trace
  exact trace

theorem last (checked : Law) {f : File} {x : State} {s i g h}
    (ready : PublicDriver.Ready f x s) (atI : x.db.readers.active i = some g)
    (mem : h ∈ g.users) (done : (Readers.rest g h).isEmpty = true)
    (one : references x g.snap.id = some 1) :
    references (released x i g h) g.snap.id = none ∧
    ∃ t, UsesAll t 0 0 ∧ Freed t 0 0 := by
  have trace := (checked f x s i g h ready atI mem).1
  simp only [Traces, done] at trace
  obtain ⟨_, count, final, ⟨t, used⟩, freed⟩ := trace
  have zero := Nat.succ.inj (Option.some.inj (count.symm.trans one))
  have release := freed t used
  obtain ⟨n, k⟩ := Nat.add_eq_zero_iff.mp zero
  rw [n, k] at final used release
  exact ⟨final, t, used, release⟩

end MVCC.ReleaseLive.Client
