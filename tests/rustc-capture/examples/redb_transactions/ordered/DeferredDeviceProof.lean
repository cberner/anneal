-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredDeviceClient
import NativeWitness

namespace MVCC.DeferredDevice
open ReturnCode DeferredTurns Segments

variable {b : Batch} {data lookup reg : Bool} {s : Memory}

def Stored (b : Batch) (s : Memory) :=
  Pending b s ∧ s.data.tags.locals 192 = .scalar 0 ∧ s.env 192 = .lit 0

def fork (data : Bool) := Flow.select (Slots.bit data) 63 [(0, 64)]

def suffix (b : Batch) (lookup reg : Bool) :=
  if lookup then [1, 0] else if reg then [0, 1, 0] else 0 :: 0 :: draining b.pages

theorem noLookup (h : Stored b s) :
    Returns (request b data ⟨false, true, reg⟩) (some 65) s [1, 0] := by
  obtain ⟨pending, zero, lit⟩ := h
  refine before (xs := [1]) (ds := [0]) (next := some 99)
    (pred := Dropping b 0) 13 ?_ (fun _ x => stopped x (.inl rfl) rfl)
  cases reg <;> exact ⟨rfl, rfl, pending, rfl, zero, lit⟩

theorem noRegistration (h : Stored b s) :
    Returns (request b data ⟨false, false, true⟩) (some 65) s [0, 1, 0] := by
  obtain ⟨pending, zero, lit⟩ := h
  refine before (xs := [0, 1]) (ds := [0]) (next := some 99)
    (pred := Dropping b 0) 16 ?_ (fun _ x => stopped x (.inl rfl) rfl)
  exact ⟨rfl, rfl, pending, rfl, zero, lit⟩

theorem tracker (h : Stored b s) :
    Returns (request b data ⟨false, lookup, reg⟩) (some 65) s (suffix b lookup reg) := by
  cases lookup with
  | true => exact noLookup h
  | false =>
    cases reg with
    | true => exact noRegistration h
    | false =>
      refine before (xs := [0, 0]) (ds := draining b.pages) (next := some 80)
        (pred := Drain b b.pages) 13 ?_ (fun _ x => drain x rfl)
      obtain ⟨source, pushed, ready, freed⟩ := h.1
      have empty : s.data.freed.reverse ++ b.pages = b.pages := by rw [freed]; rfl
      exact ⟨rfl, rfl, ready, empty, source, pushed⟩

theorem pinning (h : Stored b s) :
    Returns (request b data ⟨false, lookup, reg⟩) (some (fork data)) s (suffix b lookup reg) := by
  refine before (xs := []) (ds := suffix b lookup reg) (next := some 65)
    (pred := Stored b) 1 ?_ (fun _ x => tracker x)
  cases data <;> exact ⟨rfl, rfl, h⟩

def Recorded (b : Batch) (data : Bool) (s : Memory) :=
  Stored b s ∧ s.data.tags.locals 4 = .scalar (Slots.bit data) ∧ s.env 4 = .input 4

theorem recorded (h : Recorded b data s) :
    Returns (request b data ⟨false, lookup, reg⟩) (some 62) s
      (Slots.bit data :: suffix b lookup reg) := by
  obtain ⟨stored, flag, origin⟩ := h
  let ss : List MirView.Statement := [.dead 134, .dead 133, .dead 130, .dead 131,
    .dead 129, .live 135, .live 136, .assign ⟨136, []⟩ (.use (.copy ⟨4, []⟩) true)]
  let q := request b data ⟨false, lookup, reg⟩
  let t := (afterStatements q 62 s ss).getD s
  refine Segments.branch (ss := ss) (t := t) (a := .move ⟨136, []⟩)
    (arms := [(0, 64)]) (other := 63) rfl rfl ?_ ?_ rfl ?_ rfl
  · change TagRun.scalar t.data.tags _ = _
    unfold TagRun.scalar
    have read : TagRun.operand t.data.tags.locals (.move ⟨136, []⟩) =
        .scalar (Slots.bit data) := flag
    rw [read]
  · change Flow.possible (s.env 4) _ = true
    rw [origin]
    rfl
  · exact pinning (s := t) stored

theorem noBarrier (h : Ready b data s) :
    Returns (request b data ⟨true, lookup, reg⟩) (some 55) s [1, 1] := by
  obtain ⟨pending, _, _, one, lit⟩ := h
  refine before (xs := [1]) (ds := [1]) (next := some 99)
    (pred := Dropping b 1) 9 ?_ (fun _ x => stopped x (.inr rfl) rfl)
  cases lookup <;> cases reg <;> exact ⟨rfl, rfl, pending, rfl, one, lit⟩

theorem publish (r : Replies) (h : Ready b data s) :
    Returns (request b data r) (some 55) s (after data b.pages r.late) := by
  obtain ⟨io, l, g⟩ := r
  cases io with
  | true => exact noBarrier h
  | false =>
    obtain ⟨pending, flag, origin, _, _⟩ := h
    have tail : after data b.pages (Replies.late ⟨false, l, g⟩) =
        [0] ++ Slots.bit data :: suffix b l g := by cases l <;> cases g <;> rfl
    rw [tail]
    refine before (next := some 62) (pred := Recorded b data) 6 ?_ (fun _ x => recorded x)
    cases l <;> cases g <;> exact ⟨rfl, rfl, ⟨pending, rfl, rfl⟩, flag, origin⟩

theorem gather {ps acc} (r : Replies) (h : Pull data ps acc s)
    (order : acc.reverse ++ ps = b.initial) :
    Returns (request b data r) (some 27) s
      (extracting ps ([0, 0, 0] ++ after data b.pages r.late)) := by
  induction ps generalizing s acc with
  | nil =>
    rw [List.append_nil] at order
    exact before (ds := after data b.pages r.late) 23 (stored h order)
      (fun _ x => publish r x)
  | cons p ps ih =>
    refine before (ds := extracting ps ([0, 0, 0] ++ after data b.pages r.late)) 4
      (push h) (fun _ x => ih x ?_)
    rw [List.reverse_cons, List.append_assoc]
    exact order

theorem law : Law := by
  intro b data r
  apply Segments.valid Links.law.allCommitMir.link_volatileCommit
  exact before (ds := extracting b.initial ([0, 0, 0] ++ after data b.pages r.late))
    24 (beginPull b data r) (fun _ x => gather r x rfl)

end MVCC.DeferredDevice

namespace MVCC.DeferredDevice.Client
open DeviceCall

-- Distinguish a callback suffix and repeated page numbers. The
-- iterator service itself need not promise uniqueness for this law.
theorem order (M) (i : Invocation M State)
    (ran : Started (request ⟨[8, 5], [8, 2]⟩ true ⟨false, false, false⟩) i) :
    let s := i.view.read i.input.after
    s.freed.reverse = [8, 5, 8, 2] ∧ s.freed.reverse ≠ [8, 8, 5, 2] := by
  have ok := law ⟨[8, 5], [8, 2]⟩ true ⟨false, false, false⟩
  obtain ⟨t, used⟩ := ok.records
  have same := (ok.bound M i ran t used).result.2.2.2.2
  exact ⟨same, fun other => by cases same.symm.trans other⟩

theorem late (M) (i : Invocation M State)
    (ran : Started (request ⟨[8, 5], [2]⟩ true ⟨false, false, true⟩) i) :
    let s := i.view.read i.input.after
    s.drain = [8, 5, 2] ∧ s.freed.reverse = [] := by
  have ok := law ⟨[8, 5], [2]⟩ true ⟨false, false, true⟩
  obtain ⟨t, used⟩ := ok.records
  exact (ok.bound M i ran t used).result.2.2.2

end MVCC.DeferredDevice.Client
