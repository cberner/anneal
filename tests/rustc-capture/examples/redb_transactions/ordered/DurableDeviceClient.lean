-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableDevice
import Segments

namespace MVCC.DurableDevice
open DurableTurns Segments ReplayDevice

abbrev Memory := Tracked State

variable {b : Batch} {r : Replies} {s : Memory}
variable {rows acc : QueueIndex.Vectors} {i : Nat} {ps : List Nat}

def Pending (b : Batch) (s : Memory) :=
  s.data.direct = b.direct ∧ s.data.freed = []

def Saving (b : Batch) (r : Replies) (rows acc : QueueIndex.Vectors) (s : Memory) :=
  s.data.rows = rows ∧ s.data.stored = acc ∧ Pending b s ∧
    s.data.tags.locals 1 = writer r.quick ∧ s.env 1 = .input 1

theorem beginSave (b r) :
    Cut (request b r) 4 (some 0) (start (initial b r)) [] (some 4)
      (Saving b r b.pending []) :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem store (h : Saving b r ((i, ps) :: rows) acc s) :
    Cut (request b r) 8 (some 4) s [1, 0] (some 4)
      (Saving b r rows ((i, ps) :: acc)) := by
  obtain ⟨⟨tags, source, saved, direct, freed⟩, writes⟩ := s
  obtain ⟨e, a, rest⟩ := h
  change source = _ at e
  cases e
  cases a
  exact ⟨rfl, rfl, rfl, rfl, rest⟩

def Saved (b : Batch) (s : Memory) :=
  s.data.rows = [] ∧ s.data.stored.reverse = b.pending

-- The cleanup switches use these two drop flags. The first tracks
-- the system lock guard, the second the allocation vector.
def Moved (s : Memory) :=
  s.data.tags.locals 232 = .scalar 0 ∧ s.env 232 = .lit 0

def Held (b : Batch) (s : Memory) :=
  Saved b s ∧ Pending b s ∧ Moved s ∧
    s.data.tags.locals 231 = .scalar 1 ∧ s.env 231 = .lit 1

def Ready (b : Batch) (r : Replies) (s : Memory) :=
  Held b s ∧ s.data.tags.locals 1 = writer r.quick ∧ s.env 1 = .input 1

-- Separate the held-allocation check from the table scan. The
-- loop has ended but no pending vector has been moved since then.
theorem held (h : Saving b r [] acc s) :
    Cut (request b r) 18 (some 4) s [0, 0, 0] (some 30)
      (Saving b r [] acc) := by
  obtain ⟨⟨tags, source, saved, direct, freed⟩, writes⟩ := s
  obtain ⟨e, a, pending, w⟩ := h
  change source = _ at e
  cases e
  exact ⟨rfl, rfl, rfl, a, pending, w⟩

theorem prepare (h : Saving b r [] acc s) (order : acc.reverse = b.pending) :
    Cut (request b r) 23 (some 30) s [0, 0, 0, 0] (some 140)
      (Ready b r) := by
  obtain ⟨⟨tags, source, saved, direct, freed⟩, writes⟩ := s
  obtain ⟨e, a, pending, w⟩ := h
  change source = _ at e
  cases e
  cases a
  exact ⟨rfl, rfl, ⟨⟨rfl, order⟩, pending, ⟨rfl, rfl⟩, rfl, rfl⟩, w⟩

def Returned (b : Batch) (r : Replies) (s : Memory) :=
  Completed b r s.data ∧ Moved s

theorem skip (h : Returned b r s) : Returns (request b r) (some 159) s [0] := by
  obtain ⟨done, flag, origin⟩ := h
  refine Segments.branch (ss := []) (t := s) (a := .copy ⟨232, []⟩)
    (arms := [(0, 131)]) (other := 158) rfl rfl ?_ ?_ rfl ?_ rfl
  · change TagRun.scalar s.data.tags _ = _
    unfold TagRun.scalar
    have read : TagRun.operand s.data.tags.locals (.copy ⟨232, []⟩) = .scalar 0 := flag
    rw [read]
  · change Flow.possible (s.env 232) 0 = true
    rw [origin]
    rfl
  · exact last 1 ⟨rfl, rfl, done⟩

def Draining (b : Batch) (ps : List Nat) (s : Memory) :=
  s.data.direct = ps ∧ s.data.freed.reverse ++ ps = b.direct ∧
    Saved b s ∧ Moved s

theorem release (h : Draining b (i :: ps) s) :
    Cut (request b r) 6 (some 93) s [1] (some 93) (Draining b ps) := by
  obtain ⟨⟨tags, source, saved, direct, freed⟩, writes⟩ := s
  obtain ⟨e, a, rest⟩ := h
  change direct = _ at e
  cases e
  refine ⟨rfl, rfl, rfl, ?_, rest⟩
  change (i :: freed).reverse ++ ps = _
  rw [List.reverse_cons, List.append_assoc]
  exact a

variable {quick damaged : Bool} {post : Option Bool}

theorem exhausted (h : Draining b [] s) :
    Returns (request b ⟨quick, damaged, false, post⟩) (some 93) s (0 :: finish post) := by
  obtain ⟨⟨tags, source, saved, direct, freed⟩, writes⟩ := s
  obtain ⟨e, a, ⟨gone, kept⟩, moved⟩ := h
  change direct = _ at e
  cases e
  rw [List.append_nil] at a
  cases post with
  | none =>
    refine pause (xs := [0, 0]) (ds := []) (next := some 116) 8 ⟨rfl, rfl, trivial⟩ ?_
    exact last 6 ⟨rfl, rfl, rfl, gone, kept, rfl, a⟩
  | some err =>
    cases err with
    | false =>
      refine pause (xs := [0, 1]) (ds := [0, 0]) (next := some 105) 8 ⟨rfl, rfl, trivial⟩ ?_
      refine pause (xs := [0, 0]) (ds := []) (next := some 113) 7 ⟨rfl, rfl, trivial⟩ ?_
      refine pause (xs := []) (ds := []) (next := some 144) 1 ⟨rfl, rfl, trivial⟩ ?_
      exact last 5 ⟨rfl, rfl, rfl, gone, kept, rfl, a⟩
    | true =>
      refine pause (xs := [0, 1]) (ds := [0, 1, 0, 0]) (next := some 105)
        8 ⟨rfl, rfl, trivial⟩ ?_
      refine pause (xs := [0, 1]) (ds := [0, 0]) (next := some 114) 7 ⟨rfl, rfl, trivial⟩ ?_
      refine pause (xs := []) (ds := [0, 0]) (next := some 145) 2 ⟨rfl, rfl, trivial⟩ ?_
      refine before (xs := [0]) (ds := [0]) (next := some 159)
        (pred := Returned b ⟨quick, damaged, false, some true⟩) 8 ?_ (fun _ x => skip x)
      exact ⟨rfl, rfl, ⟨rfl, gone, kept, rfl, a⟩, moved⟩

theorem drain (h : Draining b ps s) :
    Returns (request b ⟨quick, damaged, false, post⟩) (some 93) s
      (clearing ps (finish post)) := by
  induction ps generalizing s with
  | nil => exact exhausted h
  | cons p ps ih =>
    exact before (ds := clearing ps (finish post)) 6 (release h) (fun _ x => ih x)

end MVCC.DurableDevice
