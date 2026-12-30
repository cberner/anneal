-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyDeviceClient

namespace MVCC.EarlyDevice
open Segments ReturnCode

theorem pending (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .pending) := by
  apply Segments.valid Links.law.allCommitMir.link_volatileCommit
  refine pause (xs := [1]) (ds := [1]) (next := some 116)
    8 ⟨rfl, rfl, trivial⟩ ?_
  exact last 4 ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem firstFlush (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .firstFlush) := by
  apply Segments.valid Links.law.allCommitMir.link_volatileCommit
  refine pause (xs := [0]) (ds := [1, 1, 1]) (next := some 10)
    8 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [1]) (ds := [1, 1]) (next := some 113)
    10 ⟨rfl, rfl, trivial⟩ ?_
  exact last 10 ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem storeBegin (n : Nat) (r : Repair) (ds : List Nat) :
    Cut (runAt .deferred n r (site .store) ds) 24 (some 0)
      (ReplayDevice.start (initial .deferred n r)) [0, 0] (some 27) (Pushing n) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem store (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .store) := by
  refine extract (xs := [0, 1, 0, 1]) n (storeBegin n r _) rfl ?_
  intro s h
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, flag⟩ := h
  change left = _ at e
  cases e
  refine pause (xs := [0, 1]) (ds := [0, 1]) (next := some 38)
    8 ⟨rfl, rfl, trivial⟩ ?_
  refine Segments.before (xs := [0]) (ds := [1]) (next := some 99)
    (pred := Returned (site .store) 192) 9 ?_ (fun _ x => dropSystem x)
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, flag⟩

private theorem secondFlushBegin (n : Nat) (r : Repair) (ds : List Nat) :
    Cut (runAt .deferred n r (site .secondFlush) ds) 24 (some 0)
      (ReplayDevice.start (initial .deferred n r)) [0, 0] (some 27) (Pushing n) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem secondFlush (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .secondFlush) := by
  refine extract (xs := [0, 0, 1, 0, 1]) n (secondFlushBegin n r _) rfl ?_
  intro s h
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, flag⟩ := h
  change left = _ at e
  cases e
  refine pause (xs := [0, 0]) (ds := [1, 0, 1]) (next := some 37)
    8 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [1]) (ds := [0, 1]) (next := some 93)
    7 ⟨rfl, rfl, trivial⟩ ?_
  refine Segments.before (xs := [0]) (ds := [1]) (next := some 99)
    (pred := Returned (site .secondFlush) 192) 8 ?_ (fun _ x => dropSystem x)
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, flag⟩

private theorem finalizeBegin (n : Nat) (r : Repair) (ds : List Nat) :
    Cut (runAt .deferred n r (site .finalize) ds) 24 (some 0)
      (ReplayDevice.start (initial .deferred n r)) [0, 0] (some 27) (Pushing n) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem finalize (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .finalize) := by
  refine extract (xs := [0, 0, 0, 1, 0, 1]) n (finalizeBegin n r _) rfl ?_
  intro s h
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, flag⟩ := h
  change left = _ at e
  cases e
  refine pause (xs := [0, 0]) (ds := [0, 1, 0, 1]) (next := some 37)
    8 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [0, 1]) (ds := [0, 1]) (next := some 93)
    10 ⟨rfl, rfl, trivial⟩ ?_
  refine Segments.before (xs := [0]) (ds := [1]) (next := some 99)
    (pred := Returned (site .finalize) 192) 8 ?_ (fun _ x => dropSystem x)
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, flag⟩

end MVCC.EarlyDevice
