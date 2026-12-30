-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepDevice
import Segments
import NativeWitness

namespace MVCC.SweepDevice
open Segments

abbrev Memory := ReplayDevice.Tracked State

def progress (lo : Option Nat) (hi : Nat) (ids : List Nat) (acc : List (List Nat)) : Log :=
  ⟨some (some (lo.getD hi), hi), some hi, ids, acc, []⟩

variable {lo : Option Nat} {hi i : Nat} {d u ids : List Nat} {acc : List (List Nat)}
variable {m : Memory}

theorem durablePath (hi d u bad) :
    let q := durable hi d u bad
    Returns q (some 0) (ReplayDevice.start q.initial) q.path := by
  match bad with
  | some .data =>
    refine pause (xs := [1, 1]) (ds := []) (next := some 32)
      11 ⟨rfl, rfl, trivial⟩ ?_
    exact last 5 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some .system =>
    refine pause (xs := [1, 0]) (ds := [1]) (next := some 29)
      10 ⟨rfl, rfl, trivial⟩ ?_
    refine pause (xs := [1]) (ds := []) (next := some 18) 4 ⟨rfl, rfl, trivial⟩ ?_
    refine pause (xs := []) (ds := []) (next := some 31) 2 ⟨rfl, rfl, trivial⟩ ?_
    exact last 5 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    refine pause (xs := [1, 0]) (ds := [0]) (next := some 29)
      10 ⟨rfl, rfl, trivial⟩ ?_
    refine pause (xs := [0]) (ds := []) (next := some 17) 4 ⟨rfl, rfl, trivial⟩ ?_
    refine pause (xs := []) (ds := []) (next := some 30) 2 ⟨rfl, rfl, trivial⟩ ?_
    exact last 6 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem failed (lo hi d u) :
    Returns (deferred lo hi d u true) (some 0) (ReplayDevice.start (begin hi)) [1, 1] := by
  refine pause (xs := [1, 1]) (ds := []) (next := some 27) 12 ⟨rfl, rfl, trivial⟩ ?_
  exact last 3 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem loop (ids : List Nat) (h : m.data.log = progress lo hi ids acc)
    (marked : acc.reverse ++ (ids.map fun k => [k]) = (d ++ u).map fun k => [k]) :
    Returns (deferred lo hi d u false) (some 17) m (HorizonDevice.turns ids) := by
  induction ids generalizing m acc with
  | nil =>
    obtain ⟨⟨arg, writes, log⟩, origins⟩ := m
    change log = _ at h
    cases h
    rw [List.map_nil, List.append_nil] at marked
    refine pause (xs := [0]) (ds := []) (next := some 20) 2 ⟨rfl, rfl, trivial⟩ ?_
    exact last 3 ⟨rfl, rfl, rfl, rfl, rfl, marked, rfl⟩
  | cons i ids ih =>
    obtain ⟨⟨arg, writes, log⟩, origins⟩ := m
    change log = _ at h
    cases h
    refine pause (xs := [1]) (ds := HorizonDevice.turns ids)
      (next := some 19) 2 ⟨rfl, rfl, trivial⟩ ?_
    refine before (xs := []) (ds := HorizonDevice.turns ids) (next := some 17)
      (pred := fun t => t.data.log = progress lo hi ids ([i] :: acc))
      3 ⟨rfl, rfl, rfl⟩ ?_
    intro t seen
    apply ih seen
    rw [List.reverse_cons, List.append_assoc]
    exact marked

end MVCC.SweepDevice
