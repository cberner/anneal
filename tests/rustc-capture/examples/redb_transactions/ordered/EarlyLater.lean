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
open Segments ReturnCode MirEvidenceCommitMir

-- The writer flag is live across both loops. The allocation has
-- already moved, and the guard for the system tree is now armed.
def Moved (s : Memory) := s.data.left = 0 ∧ Flag s 232 0 ∧ Flag s 231 1

def Ready (r : Repair) (s : Memory) :=
  Moved s ∧ s.data.tags.locals 1 = DurableDevice.writer r.quick ∧ s.env 1 = .input 1

variable {r : Repair} {s : Memory} {n stop : Nat} {ds xs : List Nat}

private theorem repairPrefix {s : Memory} {r : Repair} {n : Nat} {ds : List Nat}
    (h : Before r 0 s) :
    Cut (runAt .immediate n r (site .repair) ds) 18 (some 4) s [0, 0, 0] (some 30)
      (Before r 0) := by
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, rest⟩ := h
  change left = _ at e
  cases e
  exact ⟨rfl, rfl, rfl, rest⟩

private theorem repairReady (h : Before r 0 s) :
    Cut (runAt .immediate n r (site .repair) ds) 23 (some 30) s [0, 0, 0, 0] (some 140)
      (Ready r) := by
  obtain ⟨left, _, rest⟩ := h
  exact ⟨rfl, rfl, ⟨left, ⟨rfl, rfl⟩, rfl, rfl⟩, rest⟩

private theorem checksumPrefix {s : Memory} {r : Repair} {n : Nat} {ds : List Nat}
    (h : Before r 0 s) :
    Cut (runAt .immediate n r (site .checksum) ds) 18 (some 4) s [0, 0, 0] (some 30)
      (Before r 0) := by
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, rest⟩ := h
  change left = _ at e
  cases e
  exact ⟨rfl, rfl, rfl, rest⟩

private theorem checksumReady (h : Before r 0 s) :
    Cut (runAt .immediate n r (site .checksum) ds) 23 (some 30) s [0, 0, 0, 0] (some 140)
      (Ready r) := by
  obtain ⟨left, _, rest⟩ := h
  exact ⟨rfl, rfl, ⟨left, ⟨rfl, rfl⟩, rfl, rfl⟩, rest⟩

def branch (r : Repair) := Flow.select (Slots.bit r.quick) 58 [(0, 68)]

theorem quick (h : Ready r s)
    (tail : ∀ t, Moved t → Returns (runAt .immediate n r stop ds) (some (branch r)) t xs) :
    Returns (runAt .immediate n r stop ds) (some 140) s (Slots.bit r.quick :: xs) := by
  obtain ⟨moved, flag, env⟩ := h
  let ty := (body_durableCommit.locals[120]?).getD 0
  let place : MirView.Place := ⟨1, [.deref, .field 13 ty]⟩
  let ss : List MirView.Statement := [.dead 111, .dead 106, .dead 105, .live 119,
    .live 120, .assign ⟨120, []⟩ (.use (.copy place) true)]
  let t := (afterStatements (runAt .immediate n r stop ds) 140 s ss).getD s
  refine Segments.branch (ss := ss) (t := t) (a := .move ⟨120, []⟩)
    (arms := [(0, 68)]) (other := 58) rfl rfl ?_ ?_ rfl ?_ rfl
  · change TagRun.scalar t.data.tags _ = _
    unfold TagRun.scalar
    have read : TagRun.operand t.data.tags.locals (.move ⟨120, []⟩) =
        .scalar (Slots.bit r.quick) := by
      change TagRun.load s.data.tags.locals place = _
      unfold TagRun.load place
      rw [flag]
      rfl
    rw [read]
  · change Flow.possible (.field (s.env 1) 13) _ = true
    rw [env]
    rfl
  · exact tail t moved

def ErrorAt (stop : Nat) (s : Memory) :=
  Failed stop s.data ∧ Flag s 232 0 ∧ Flag s 231 1

theorem closed (h : Failed stop s.data ∧ Flag s 232 0) :
    Returns (runAt .immediate n r stop ds) (some 159) s [0] := by
  obtain ⟨out, val, origin⟩ := h
  refine Segments.branch (ss := []) (t := s) (a := .copy ⟨232, []⟩)
    (arms := [(0, 131)]) (other := 158) rfl rfl ?_ ?_ rfl ?_ rfl
  · change TagRun.scalar s.data.tags _ = _
    unfold TagRun.scalar
    have read : TagRun.operand s.data.tags.locals (.copy ⟨232, []⟩) = .scalar 0 := val
    rw [read]
  · change Flow.possible (s.env 232) 0 = true
    rw [origin]
    rfl
  · exact last 1 ⟨rfl, rfl, out⟩

theorem dispose (h : ErrorAt stop s) :
    Returns (runAt .immediate n r stop ds) (some 125) s [1, 0] := by
  obtain ⟨out, keep, val, origin⟩ := h
  let t := (afterStatements (runAt .immediate n r stop ds) 125 s [.dead 89]).getD s
  refine Segments.branch (ss := [.dead 89]) (t := t) (a := .copy ⟨231, []⟩)
    (arms := [(0, 126)]) (other := 151) rfl rfl ?_ ?_ rfl ?_ rfl
  · change TagRun.scalar t.data.tags _ = _
    unfold TagRun.scalar
    have read : TagRun.operand t.data.tags.locals (.copy ⟨231, []⟩) = .scalar 1 := val
    rw [read]
  · change Flow.possible (s.env 231) 1 = true
    rw [origin]
    rfl
  · exact Segments.before (xs := []) (ds := [0]) (next := some 159)
      (pred := fun t => Failed stop t.data ∧ Flag t 232 0)
      4 ⟨rfl, rfl, out, keep⟩ (fun _ x => closed x)

theorem repair (n : Nat) : DeviceCall.Valid (request n .enabled .repair) := by
  apply enter (xs := [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0]) n
  intro s h
  refine Segments.before (ds := [0, 0, 0, 0, 1, 0, 1, 1, 0]) 18 (repairPrefix h) ?_
  intro t ok
  refine Segments.before (ds := [1, 0, 1, 1, 0]) 23 (repairReady ok) ?_
  intro u ready
  refine quick (xs := [0, 1, 1, 0]) ready ?_
  intro v m
  obtain ⟨left, flags⟩ := m
  refine Segments.before (xs := [0, 1]) (ds := [1, 0]) (next := some 125)
    (pred := ErrorAt (site .repair)) 11 ?_ (fun _ x => dispose x)
  exact ⟨rfl, rfl, ⟨rfl, rfl, left⟩, flags⟩

theorem finalizeError (h : Moved s) :
    Returns (runAt .immediate n r (site .checksum) ds) (some 69) s [1, 1, 0] := by
  obtain ⟨left, flags⟩ := h
  refine Segments.before (xs := [1]) (ds := [1, 0]) (next := some 125)
    (pred := ErrorAt (site .checksum)) 8 ?_ (fun _ x => dispose x)
  exact ⟨rfl, rfl, ⟨rfl, rfl, left⟩, flags⟩

theorem tryRepair (h : Ready r s) :
    Returns (runAt .immediate n r (site .checksum) ds) (some 140) s (r.ds ++ [1, 1, 0]) := by
  cases r with
  | off =>
    refine quick (xs := [1, 1, 0]) h ?_
    intro t m
    exact Segments.before (xs := []) (ds := [1, 1, 0]) (next := some 69) (pred := Moved)
      1 ⟨rfl, rfl, m⟩ (fun _ x => finalizeError x)
  | blocked =>
    refine quick (xs := [1, 1, 1, 0]) h ?_
    intro t m
    exact Segments.before (xs := [1]) (ds := [1, 1, 0]) (next := some 69) (pred := Moved)
      5 ⟨rfl, rfl, m⟩ (fun _ x => finalizeError x)
  | enabled =>
    refine quick (xs := [0, 0, 1, 1, 0]) h ?_
    intro t m
    exact Segments.before (xs := [0, 0]) (ds := [1, 1, 0]) (next := some 69) (pred := Moved)
      8 ⟨rfl, rfl, m⟩ (fun _ x => finalizeError x)

theorem checksum (n : Nat) (r : Repair) :
    DeviceCall.Valid (request n r .checksum) := by
  apply enter (xs := Early.path r .checksum) n
  intro s h
  refine Segments.before (ds := [0, 0, 0, 0] ++ r.ds ++ [1, 1, 0]) 18 (checksumPrefix h) ?_
  intro t ok
  exact Segments.before (ds := r.ds ++ [1, 1, 0]) 23 (checksumReady ok)
    (fun _ x => tryRepair x)

end MVCC.EarlyDevice
