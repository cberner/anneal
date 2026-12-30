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

theorem data (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .data) := by
  apply enter (xs := [1, 1, 1]) n
  intro s h
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, flag, _⟩ := h
  change left = _ at e
  cases e
  refine pause (xs := [1, 1]) (ds := [1]) (next := some 12)
    5 ⟨rfl, rfl, trivial⟩ ?_
  refine Segments.before (xs := []) (ds := [1]) (next := some 159)
    (pred := Returned (site .data) 232) 5 ?_ (fun _ x => dropData x)
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, flag⟩

theorem hold (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .hold) := by
  apply enter (xs := [0, 1, 1]) n
  intro s h
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, flag, _⟩ := h
  change left = _ at e
  cases e
  refine pause (xs := [0, 1]) (ds := [1]) (next := some 19)
    8 ⟨rfl, rfl, trivial⟩ ?_
  refine Segments.before (xs := []) (ds := [1]) (next := some 159)
    (pred := Returned (site .hold) 232) 5 ?_ (fun _ x => dropData x)
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, flag⟩

theorem oldest (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .oldest) := by
  apply enter (xs := [0, 0, 1, 1]) n
  intro s h
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, flag, _⟩ := h
  change left = _ at e
  cases e
  refine pause (xs := [0, 0]) (ds := [1, 1]) (next := some 21)
    10 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [1]) (ds := [1]) (next := some 28)
    6 ⟨rfl, rfl, trivial⟩ ?_
  refine Segments.before (xs := []) (ds := [1]) (next := some 159)
    (pred := Returned (site .oldest) 232) 5 ?_ (fun _ x => dropData x)
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, flag⟩

theorem sweep (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .sweep) := by
  apply enter (xs := [0, 0, 0, 1, 1]) n
  intro s h
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, flag, _⟩ := h
  change left = _ at e
  cases e
  refine pause (xs := [0, 0]) (ds := [0, 1, 1]) (next := some 21)
    10 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [0]) (ds := [1, 1]) (next := some 30)
    8 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [1]) (ds := [1]) (next := some 35)
    4 ⟨rfl, rfl, trivial⟩ ?_
  refine Segments.before (xs := []) (ds := [1]) (next := some 159)
    (pred := Returned (site .sweep) 232) 4 ?_ (fun _ x => dropData x)
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, flag⟩

theorem allocated (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .allocated) := by
  apply enter (xs := [0, 0, 0, 0, 1, 0]) n
  intro s h
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, flag, _⟩ := h
  change left = _ at e
  cases e
  refine pause (xs := [0, 0]) (ds := [0, 0, 1, 0]) (next := some 21)
    10 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [0]) (ds := [0, 1, 0]) (next := some 30)
    8 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [0, 1]) (ds := [0]) (next := some 40)
    8 ⟨rfl, rfl, trivial⟩ ?_
  exact last 7 ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem systemPrefix {s : Memory} {r : Repair} {n : Nat} {ds : List Nat}
    (h : Before r 0 s) :
    Cut (runAt .immediate n r (site .system) ds) 18 (some 4) s [0, 0, 0] (some 30)
      (Before r 0) := by
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, rest⟩ := h
  change left = _ at e
  cases e
  exact ⟨rfl, rfl, rfl, rest⟩

theorem system (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .system) := by
  apply enter (xs := [0, 0, 0, 0, 0, 1, 1, 0]) n
  intro s h
  refine Segments.before (ds := [0, 0, 1, 1, 0]) 18 (systemPrefix h) ?_
  intro t u
  obtain ⟨left, _⟩ := u
  refine pause (xs := [0, 0]) (ds := [1, 1, 0]) (next := some 138)
    9 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [1]) (ds := [1, 0]) (next := some 50)
    8 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [1]) (ds := [0]) (next := some 151)
    6 ⟨rfl, rfl, trivial⟩ ?_
  exact last 6 ⟨rfl, rfl, rfl, rfl, left⟩

private theorem deletePrefix {s : Memory} {r : Repair} {n : Nat} {ds : List Nat}
    (h : Before r 0 s) :
    Cut (runAt .immediate n r (site .delete) ds) 18 (some 4) s [0, 0, 0] (some 30)
      (Before r 0) := by
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, rest⟩ := h
  change left = _ at e
  cases e
  exact ⟨rfl, rfl, rfl, rest⟩

theorem delete (n : Nat) (r : Repair) : DeviceCall.Valid (request n r .delete) := by
  apply enter (xs := [0, 0, 0, 0, 0, 0, 1, 1, 0]) n
  intro s h
  refine Segments.before (ds := [0, 0, 0, 1, 1, 0]) 18 (deletePrefix h) ?_
  intro t u
  obtain ⟨left, _⟩ := u
  refine pause (xs := [0, 0]) (ds := [0, 1, 1, 0]) (next := some 138)
    9 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [0]) (ds := [1, 1, 0]) (next := some 49)
    8 ⟨rfl, rfl, trivial⟩ ?_
  refine pause (xs := [1]) (ds := [1, 0]) (next := some 149)
    7 ⟨rfl, rfl, trivial⟩ ?_
  exact last 10 ⟨rfl, rfl, rfl, rfl, left⟩

end MVCC.EarlyDevice
