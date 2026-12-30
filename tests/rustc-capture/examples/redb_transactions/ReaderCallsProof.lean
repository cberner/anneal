-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeWitness
import ReaderCalls
import ReadProof

namespace MVCC.ReaderCalls

theorem acquiring : Acquiring :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem releasing : Releasing :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem localLocks : Local :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem selectors : Index :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem deallocates : destructor = some 1 := rfl

variable {M : Type}

theorem pair (h : Header M) : pairAt h = some (latest h).user := by
  unfold pairAt
  rw [Links.law.allTxReadMir.link_snapshot.events]
  exact ReadCode.observe_latest h

theorem captured (h : Header M) : capture h = some (latest h).user := by
  unfold capture
  rw [Links.law.allTxReadMir.link_registerRead.events, ReadCode.registration.1,
    pair]
  rfl

theorem law : Law := by
  refine ⟨acquiring, releasing, localLocks, selectors, deallocates, ?_⟩
  intro M h
  exact ⟨captured h, (captured h).trans (ReadCode.observe_latest h).symm⟩

end MVCC.ReaderCalls
