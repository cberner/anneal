-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredDevice
import Segments

namespace MVCC.DeferredDevice
open DeferredTurns Segments ReplayDevice

abbrev Memory := Tracked State

-- Keep just the live switch operands across the extraction loop.
-- The two origin checks are independent of the concrete scalars.
def Pull (data : Bool) (ps acc : List Nat) (s : Memory) :=
  s.data.source = ps ∧ s.data.pushed = acc ∧ s.data.freed = [] ∧
  s.data.tags.locals 4 = .scalar (Slots.bit data) ∧ s.env 4 = .input 4 ∧
  s.data.tags.locals 192 = .scalar 1 ∧ s.env 192 = .lit 1

variable {b : Batch} {data : Bool} {r : Replies}
variable {s : Memory} {ps acc : List Nat} {p : Nat}

theorem beginPull (b data r) :
    Cut (request b data r) 24 (some 0) (start (initial b.initial data))
      [0, 0] (some 27) (Pull data b.initial []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem push (h : Pull data (p :: ps) acc s) :
    Cut (request b data r) 4 (some 27) s [1] (some 27)
      (Pull data ps (p :: acc)) := by
  obtain ⟨⟨tags, source, pushed, drain, freed⟩, writes⟩ := s
  obtain ⟨e, a, f, regs⟩ := h
  change source = _ at e
  cases e
  cases a
  exact ⟨rfl, rfl, rfl, rfl, f, regs⟩

def Drain (b : Batch) (ps : List Nat) (s : Memory) :=
  s.data.drain = ps ∧ s.data.freed.reverse ++ ps = b.pages ∧
    s.data.source = [] ∧ s.data.pushed.reverse = b.initial

theorem free (h : Drain b (p :: ps) s) :
    Cut (request b data r) 8 (some 80) s [1, 1] (some 80) (Drain b ps) := by
  obtain ⟨⟨tags, source, pushed, drain, freed⟩, writes⟩ := s
  obtain ⟨e, a, regs⟩ := h
  change drain = _ at e
  cases e
  refine ⟨rfl, rfl, rfl, ?_, regs⟩
  change (p :: freed).reverse ++ ps = _
  rw [List.reverse_cons, List.append_assoc]
  exact a

theorem empty (h : Drain b [] s) (ok : r.late = .ok) :
    Returns (request b data r) (some 80) s [0] := by
  obtain ⟨⟨tags, source, pushed, drain, freed⟩, writes⟩ := s
  obtain ⟨e, a, gone, kept⟩ := h
  change drain = _ at e
  cases e
  rw [List.append_nil] at a
  apply last 5
  change Cut _ _ _ _ [0] none (fun t => Completed b r.late t.data)
  rw [ok]
  exact ⟨rfl, rfl, rfl, gone, kept, rfl, a⟩

theorem drain (h : Drain b ps s) (ok : r.late = .ok) :
    Returns (request b data r) (some 80) s (draining ps) := by
  induction ps generalizing s with
  | nil => exact empty h ok
  | cons p ps ih =>
    exact before (ds := draining ps) 8 (free h) (fun _ x => ih x)

def Pending (b : Batch) (s : Memory) :=
  s.data.source = [] ∧ s.data.pushed.reverse = b.initial ∧
    s.data.drain = b.pages ∧ s.data.freed = []

def Ready (b : Batch) (data : Bool) (s : Memory) :=
  Pending b s ∧ s.data.tags.locals 4 = .scalar (Slots.bit data) ∧ s.env 4 = .input 4 ∧
  s.data.tags.locals 192 = .scalar 1 ∧ s.env 192 = .lit 1

theorem stored (h : Pull data [] acc s) (ordered : acc.reverse = b.initial) :
    Cut (request b data r) 23 (some 27) s [0, 0, 0, 0] (some 55)
      (Ready b data) := by
  obtain ⟨⟨tags, source, pushed, remaining, freed⟩, writes⟩ := s
  obtain ⟨e, a, f, regs⟩ := h
  change source = _ at e
  cases e
  cases a
  refine ⟨rfl, rfl, ⟨rfl, ordered, ?_, f⟩, regs⟩
  exact congrArg (fun xs => xs ++ b.added) ordered

def Dropping (b : Batch) (n : Nat) (s : Memory) :=
  Pending b s ∧ s.data.tags.locals 0 = .result true ∧
    s.data.tags.locals 192 = .scalar n ∧ s.env 192 = .lit n

theorem stopped {n} (h : Dropping b n s) (flag : n = 0 ∨ n = 1)
    (failed : r.late.failed = true) :
    Returns (request b data r) (some 99) s [n] := by
  obtain ⟨⟨gone, pushed, ready, freed⟩, result, number, origin⟩ := h
  let ss : List MirView.Statement := [.dead 5]
  let t := (afterStatements (request b data r) 99 s ss).getD s
  refine Segments.branch (ss := ss) (t := t) (a := .copy ⟨192, []⟩)
    (arms := [(0, 100)]) (other := 117) rfl rfl ?_ ?_ rfl ?_ rfl
  · change TagRun.scalar t.data.tags _ = _
    unfold TagRun.scalar
    have read : TagRun.operand t.data.tags.locals (.copy ⟨192, []⟩) = .scalar n := number
    rw [read]
  · change Flow.possible (s.env 192) n = true
    rw [origin]
    exact Nat.beq_refl _
  · have post : Completed b r.late t.data := by
      unfold Completed
      rw [failed]
      exact ⟨result, gone, pushed, ready, congrArg List.reverse freed⟩
    cases flag with
    | inl eq => cases eq; exact last 1 ⟨rfl, rfl, post⟩
    | inr eq =>
      cases eq
      apply last 2
      change Cut _ _ _ _ [] none (fun x => Completed b r.late x.data)
      unfold Completed
      rw [failed]
      exact ⟨rfl, rfl, result, gone, pushed, ready, congrArg List.reverse freed⟩

end MVCC.DeferredDevice
