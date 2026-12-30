-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyDevice
import Segments
import NativeWitness

namespace MVCC.EarlyDevice
open Segments ReturnCode EarlyTurns ReplayDevice

abbrev Memory := Tracked State

def Flag (s : Memory) (i k : Nat) :=
  s.data.tags.locals i = .scalar k ∧ s.env i = .lit k

def Before (r : Repair) (k : Nat) (s : Memory) :=
  s.data.left = k ∧ Flag s 232 1 ∧
    s.data.tags.locals 1 = DurableDevice.writer r.quick ∧ s.env 1 = .input 1

def Pushing (k : Nat) (s : Memory) := s.data.left = k ∧ Flag s 192 1

variable {r : Repair} {s : Memory} {n stop k : Nat} {ds xs : List Nat}

theorem save (h : Before r (k + 1) s) :
    Cut (runAt .immediate n r stop ds) 8 (some 4) s [1, 0] (some 4) (Before r k) := by
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, rest⟩ := h
  change left = _ at e
  cases e
  exact ⟨rfl, rfl, rfl, rest⟩

theorem push (h : Pushing (k + 1) s) :
    Cut (runAt .deferred n r stop ds) 4 (some 27) s [1] (some 27) (Pushing k) := by
  obtain ⟨⟨tags, left⟩, writes⟩ := s
  obtain ⟨e, rest⟩ := h
  change left = _ at e
  cases e
  exact ⟨rfl, rfl, rfl, rest⟩

theorem saving (h : Before r k s)
    (finish : ∀ t, Before r 0 t → Returns (runAt .immediate n r stop ds) (some 4) t xs) :
    Returns (runAt .immediate n r stop ds) (some 4) s (repeatBefore [1, 0] k xs) := by
  induction k generalizing s with
  | zero => exact finish s h
  | succ k ih =>
    exact before (ds := repeatBefore [1, 0] k xs) 8 (save h) (fun _ x => ih x)

theorem pushing (h : Pushing k s)
    (finish : ∀ t, Pushing 0 t → Returns (runAt .deferred n r stop ds) (some 27) t xs) :
    Returns (runAt .deferred n r stop ds) (some 27) s (repeatBefore [1] k xs) := by
  induction k generalizing s with
  | zero => exact finish s h
  | succ k ih =>
    exact before (ds := repeatBefore [1] k xs) 4 (push h) (fun _ x => ih x)

-- The failed worker drops the argument still owned at the error
-- site. On a later error ownership has already passed to the callee.
def Returned (stop flag : Nat) (s : Memory) := Failed stop s.data ∧ Flag s flag 1

theorem dropData (h : Returned stop 232 s) :
    Returns (runAt .immediate n r stop ds) (some 159) s [1] := by
  obtain ⟨out, val, origin⟩ := h
  refine Segments.branch (ss := []) (t := s) (a := .copy ⟨232, []⟩)
    (arms := [(0, 131)]) (other := 158) rfl rfl ?_ ?_ rfl ?_ rfl
  · change TagRun.scalar s.data.tags _ = _
    unfold TagRun.scalar
    have read : TagRun.operand s.data.tags.locals (.copy ⟨232, []⟩) = .scalar 1 := val
    rw [read]
  · change Flow.possible (s.env 232) 1 = true
    rw [origin]
    rfl
  · exact last 2 ⟨rfl, rfl, out⟩

theorem dropSystem (h : Returned stop 192 s) :
    Returns (runAt .deferred n r stop ds) (some 99) s [1] := by
  obtain ⟨out, val, origin⟩ := h
  let t := (afterStatements (runAt .deferred n r stop ds) 99 s [.dead 5]).getD s
  refine Segments.branch (ss := [.dead 5]) (t := t) (a := .copy ⟨192, []⟩)
    (arms := [(0, 100)]) (other := 117) rfl rfl ?_ ?_ rfl ?_ rfl
  · change TagRun.scalar t.data.tags _ = _
    unfold TagRun.scalar
    have read : TagRun.operand t.data.tags.locals (.copy ⟨192, []⟩) = .scalar 1 := val
    rw [read]
  · change Flow.possible (s.env 192) 1 = true
    rw [origin]
    rfl
  · exact last 2 ⟨rfl, rfl, out⟩

theorem enter (n : Nat) (finish : ∀ t, Before r 0 t →
    Returns (runAt .immediate n r stop (repeatBefore [1, 0] n xs)) (some 4) t xs) :
    DeviceCall.Valid (runAt .immediate n r stop (repeatBefore [1, 0] n xs)) := by
  apply Segments.valid Links.law.allCommitMir.link_durableCommit
  refine Segments.before (xs := []) (ds := repeatBefore [1, 0] n xs) (next := some 4)
    (pred := Before r n) 4 ?_ (fun _ x => saving x finish)
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem extract (n : Nat)
    (start : Cut (runAt .deferred n r stop ds) 24 (some 0) (start (initial .deferred n r))
      [0, 0] (some 27) (Pushing n))
    (path : ds = 0 :: 0 :: repeatBefore [1] n xs)
    (finish : ∀ t, Pushing 0 t → Returns (runAt .deferred n r stop ds) (some 27) t xs) :
    DeviceCall.Valid (runAt .deferred n r stop ds) := by
  apply Segments.valid Links.law.allCommitMir.link_volatileCommit
  have eq : (runAt .deferred n r stop ds).path = 0 :: 0 :: repeatBefore [1] n xs := path
  rw [eq]
  exact Segments.before (ds := repeatBefore [1] n xs) 24 start (fun _ x => pushing x finish)

end MVCC.EarlyDevice
