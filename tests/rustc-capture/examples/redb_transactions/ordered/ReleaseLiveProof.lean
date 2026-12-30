-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReleaseLiveClient
import LockRunProof
import ReaderFramesProof
import ReaderRunProof
import PublicDriverProof

namespace MVCC.ReleaseLive
open Isolation PublicMap GuardOps ReaderCounts

theorem release (n k : Nat) :
    (∃ t, UsesAll t n k) ∧ ∀ t, UsesAll t n k → Freed t n k := by
  obtain ⟨⟨⟨g, owner⟩, a⟩, ⟨⟨r, tracker⟩, b⟩, ⟨⟨u, locks⟩, _⟩,
    ⟨d, entry⟩, _⟩ := ReaderFrames.law.2.2.2.1 n k
  exact ⟨⟨⟨g, r, u, d⟩, owner, tracker, locks, entry⟩, fun _ t =>
    let ran := (((DecrementRun.law.1 (n + k)).2 _).mp t.entry)
    let last := (((LockRun.law.1 .release n k trivial).2 _).mp t.locks)
    let exits := ReaderRun.law.2.2.2.2.2.2.2.2
    ⟨a _ t.owner, b _ t.tracker, last.2, ran.2, ran.1, last.1,
      (exits.1.2.1 _).mp t.owner, (exits.2.2.1 _).mp t.tracker⟩⟩

theorem fromCalls {n k t} (done : Freed t n k) : UsesAll t n k := by
  have exits := ReaderRun.law.2.2.2.2.2.2.2.2
  exact ⟨(exits.1.2.1 _).mpr done.destructor,
    (exits.2.2.1 _).mpr done.deallocation,
    ((LockRun.law.1 .release n k trivial).2 _).mpr ⟨done.machine, done.locks⟩,
    ((DecrementRun.law.1 _).2 _).mpr ⟨done.counted, done.entry⟩⟩

theorem traces {x : State} {i g h}
    (count : Releases x.db.readers (others x) i g h) : Traces x i g h := by
  obtain ⟨releasedAll, _, owners, dropped⟩ := count
  have changed := releasedAll.2.2.2.2.2
  cases done : (Readers.rest g h).isEmpty with
  | false =>
    rw [done] at owners
    rw [ReaderCounts.drop, owners] at dropped
    rw [Traces, done]
    exact ⟨owners, Option.some.inj dropped⟩
  | true =>
    rw [done] at owners changed
    rw [Traces, done]
    refine ⟨owners, ?_, rfl, release _ _⟩
    unfold references live total
    rw [changed.2.1, Nat.succ_add, Nat.succ_add]
    rfl

theorem law (driver : PublicDriver.Law) : Law := by
  intro f x s i g h ready atI mem
  have counts := releaseGuard (others x) ready.valid.readers atI mem
  have op : PublicDriver.Invoke f x s (.client (.read (.drop i h))) (released x i g h) s :=
    .read (.drop h atI mem)
  exact ⟨traces counts, ⟨_, atI, mem, counts, rfl, counts.2.2.2⟩,
    fun c => (driver f).2 _ _ ready |>.2 _ _ _ c _ (.snoc .nil op .drop)⟩

end MVCC.ReleaseLive
