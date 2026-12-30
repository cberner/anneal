-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProcessDevice
import Segments

namespace MVCC.ProcessDevice
open QueueDevice ProcessLines Segments

abbrev Memory := ReplayDevice.Tracked (Machine State)

def At (s : State) (m : Memory) :=
  m.data.state = s ∧ m.data.locals 14 = .ids ∧ m.env 14 = .result 6 ∧ m.env 20 = .result 7

def next (s : State) (i : Nat) (ps : List Nat) (rest : Rows) : State :=
  let r := collect s.index ps
  { s with index := r.state, remaining := rest, filtered := ps :: s.filtered
           replacements := (i, r.kept) :: s.replacements, processed := i :: s.processed }

variable {x : Unpersisted.State} {lo hi : Nat} {data : Data}
variable {s : State} {m : Memory} {i : Nat} {ps : List Nat} {rest : Rows}

theorem first (x lo hi data) :
    let q := request x lo hi data
    Cut q 9 (some 0) (ReplayDevice.start q.initial) [] (some 9)
      (At (enter x lo hi data)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lap (h : At s m) (rows : s.remaining = (i, ps) :: rest) :
    Cut (request x lo hi data) 12 (some 9) m [1] (some 26) (At (next s i ps rest)) := by
  obtain ⟨⟨initial, writes, current⟩, log⟩ := m
  obtain ⟨eq, held⟩ := h
  change current = s at eq
  cases eq
  obtain ⟨index, entries, query, filtered, replaced, ids⟩ := s
  change entries = _ at rows
  cases rows
  exact ⟨rfl, rfl, rfl, held⟩

theorem consistent (s : State) (i ps rest) :
    finish (next s i ps rest) rest = finish s ((i, ps) :: rest) := by
  simp only [finish, next, result, List.map_cons, List.reverse_cons, List.zip_cons_cons,
    List.append_assoc, List.cons_append, List.nil_append]

theorem back (h : At s m) :
    Cut (request x lo hi data) 1 (some 26) m [] (some 9) (At s) := by
  obtain ⟨state, regs⟩ := h
  exact ⟨rfl, rfl, state, regs⟩

theorem stop (h : At s m) (rows : s.remaining = []) :
    Cut (request x lo hi data) 3 (some 9) m [0] (some 25) (At s) := by
  obtain ⟨⟨initial, writes, current⟩, log⟩ := m
  obtain ⟨eq, held⟩ := h
  change current = s at eq
  cases eq
  obtain ⟨index, entries, query, filtered, replaced, ids⟩ := s
  change entries = _ at rows
  cases rows
  exact ⟨rfl, rfl, rfl, held⟩

end MVCC.ProcessDevice
