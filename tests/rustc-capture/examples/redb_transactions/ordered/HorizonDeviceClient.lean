-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonDevice
import Segments

namespace MVCC.HorizonDevice
open Segments

abbrev Memory := ReplayDevice.Tracked State

def Head (xs acc : List Nat) (m : Memory) :=
  m.data.log = ⟨xs, acc, []⟩ ∧ m.env 2 = .result 1 ∧ m.env 11 = .result 4

def Test (i : Nat) (xs acc : List Nat) (yes : Bool) (m : Memory) :=
  Head xs (i :: acc) m ∧ m.data.locals 19 = .number i ∧
    m.data.locals 20 = .number (Slots.bit yes) ∧ m.env 20 = .result 11

variable {ks all xs acc ids : List Nat} {i : Nat} {m : Memory}

theorem probe (h : Head (i :: xs) acc m) :
    Cut (pending ks all) 4 (some 6) m [1] (some 12)
      (Test i xs acc (ks.contains i)) := by
  obtain ⟨⟨input, values, log⟩, origins⟩ := m
  obtain ⟨eq, held⟩ := h
  change log = _ at eq
  cases eq
  exact ⟨rfl, rfl, ⟨rfl, held⟩, rfl, rfl, rfl⟩

theorem choose {yes ds} (h : Test i xs acc yes m)
    (tail : Returns (pending ks all) (if yes then some 13 else some 14) m ds) :
    Returns (pending ks all) (some 12) m (Slots.bit yes :: ds) := by
  refine Segments.branch (ss := []) (t := m) (a := .move ⟨20, []⟩)
    (arms := [(0, 14)]) (other := 13) rfl rfl ?_ ?_ rfl ?_ rfl
  · change scalar m.data _ = _
    unfold scalar
    have operand : read m.data (.move ⟨20, []⟩) = .number (Slots.bit yes) := h.2.2.1
    rw [operand]
  · change Flow.possible (m.env 20) _ = true
    rw [h.2.2.2]
    rfl
  · cases yes <;> exact tail

theorem endOfKeys (h : Head [] acc m)
    (none : PendingScan.first ks all = Option.none) (tried : acc = (visits ks all).reverse) :
    Returns (pending ks all) (some 6) m [0] := by
  obtain ⟨⟨input, values, log⟩, origins⟩ := m
  obtain ⟨eq, _⟩ := h
  change log = _ at eq
  cases eq
  exact last 5 ⟨rfl, rfl, congrArg Cell.option none.symm, tried⟩

theorem found (h : Test i xs acc true m)
    (hit : PendingScan.first ks all = some i)
    (tried : i :: acc = (visits ks all).reverse) :
    Returns (pending ks all) (some 13) m [] := by
  refine last 3 ⟨rfl, rfl, ?_, congrArg Log.probes h.1.1 |>.trans tried⟩
  change Cell.option (scalar m.data (.copy ⟨19, [.deref]⟩)) =
    .option (PendingScan.first ks all)
  unfold scalar
  have operand : read m.data (.copy ⟨19, [.deref]⟩) = .number i := h.2.1
  rw [operand, hit]

theorem advanceMark (h : m.data.log = ⟨i :: xs, [], acc⟩) :
    Cut (mark ids) 5 (some 4) m [1] (some 4)
      (fun t => t.data.log = ⟨xs, [], i :: acc⟩) := by
  obtain ⟨⟨input, values, log⟩, origins⟩ := m
  change log = _ at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

end MVCC.HorizonDevice
