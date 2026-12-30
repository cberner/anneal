-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableDisk
import NativeWitness

namespace MVCC.DurableDevice
open DurableTurns Segments MirEvidenceCommitMir

variable {b : Batch} {r : Replies} {s : Memory}

def remaining (r : Replies) := if r.quick then (if r.damaged then [1] else [0, 0]) else []

def fork (q : Bool) := Flow.select (Slots.bit q) 58 [(0, 68)]

theorem repair (r : Replies) (h : Held b s) :
    Returns (request b r) (some (fork r.quick)) s
      (remaining r ++ 0 :: closing b r.io r.post) := by
  obtain ⟨q, d, io, post⟩ := r
  cases q with
  | false =>
    change Returns _ (some 68) _ _
    exact before (xs := []) (ds := 0 :: closing b io post) (next := some 69)
      (pred := Held b) 1 ⟨rfl, rfl, h⟩ (fun _ x => publish _ x)
  | true =>
    change Returns _ (some 58) _ _
    cases d with
    | true =>
      refine pause (xs := [1]) (ds := 0 :: closing b io post) (next := some 61)
        3 ⟨rfl, rfl, trivial⟩ ?_
      exact before (xs := []) (ds := 0 :: closing b io post) (next := some 69)
        (pred := Held b) 2 ⟨rfl, rfl, h⟩ (fun _ x => publish _ x)
    | false =>
      refine pause (xs := [0]) (ds := 0 :: 0 :: closing b io post) (next := some 62)
        3 ⟨rfl, rfl, trivial⟩ ?_
      exact before (xs := [0]) (ds := 0 :: closing b io post) (next := some 69)
        (pred := Held b) 5 ⟨rfl, rfl, h⟩ (fun _ x => publish _ x)

theorem ready (h : Ready b r s) :
    Returns (request b r) (some 140) s (r.repair.ds ++ 0 :: closing b r.io r.post) := by
  obtain ⟨held, flag, env⟩ := h
  have ds : r.repair.ds = Slots.bit r.quick :: remaining r := by
    obtain ⟨q, d, _, _⟩ := r
    cases q <;> cases d <;> rfl
  rw [ds, List.cons_append]
  let ty := (body_durableCommit.locals[120]?).getD 0
  let place : MirView.Place := ⟨1, [.deref, .field 13 ty]⟩
  let ss : List MirView.Statement := [.dead 111, .dead 106, .dead 105, .live 119,
    .live 120, .assign ⟨120, []⟩ (.use (.copy place) true)]
  let t := (afterStatements (request b r) 140 s ss).getD s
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
  · exact repair r (s := t) held

def tail (b : Batch) (r : Replies) :=
  [0, 0, 0, 0, 0, 0] ++ r.repair.ds ++ (0 :: closing b r.io r.post)

theorem gather {rows acc} (h : Saving b r rows acc s)
    (order : acc.reverse ++ rows = b.pending) :
    Returns (request b r) (some 4) s (storing rows (tail b r)) := by
  induction rows generalizing s acc with
  | nil =>
    rw [List.append_nil] at order
    refine before (ds := [0, 0, 0, 0] ++ r.repair.ds ++ 0 :: closing b r.io r.post)
      18 (held h) ?_
    intro _ state
    exact before (ds := r.repair.ds ++ 0 :: closing b r.io r.post)
      23 (prepare state order) (fun _ x => ready x)
  | cons row rows ih =>
    obtain ⟨i, ps⟩ := row
    refine before (ds := storing rows (tail b r)) 8 (store h) (fun _ x => ih x ?_)
    rw [List.reverse_cons, List.append_assoc]
    exact order

theorem law : Law := by
  intro b r
  apply Segments.valid Links.law.allCommitMir.link_durableCommit
  exact before (ds := storing b.pending (tail b r))
    4 (beginSave b r) (fun _ x => gather x rfl)

namespace Client
open DeviceCall

def batch : Batch := ⟨[(7, [1, 2]), (8, [9])], [4, 5]⟩

-- Swapping the vectors would preserve both the iteration count
-- and the flattened list of transaction ids.
theorem late (M) (i : Invocation M State)
    (ran : Started (request batch ⟨true, false, false, some true⟩) i) :
    let s := i.view.read i.input.after
    s.stored.reverse ≠ [(7, [9]), (8, [1, 2])] ∧
    s.tags.locals 0 = .result true ∧ s.freed.reverse = [4, 5] := by
  have ok := law batch ⟨true, false, false, some true⟩
  obtain ⟨t, used⟩ := ok.records
  obtain ⟨val, _, stored, _, freed⟩ := (ok.bound M i ran t used).result
  refine ⟨?_, val, freed⟩
  intro e
  cases stored.symm.trans e

theorem disk (M) (i : Invocation M State)
    (ran : Started (request batch ⟨true, true, true, some true⟩) i) :
    let s := i.view.read i.input.after
    s.tags.locals 0 = .result true ∧ s.direct = [4, 5] ∧ s.freed.reverse = [] := by
  have ok := law batch ⟨true, true, true, some true⟩
  obtain ⟨t, used⟩ := ok.records
  obtain ⟨val, _, _, rest⟩ := (ok.bound M i ran t used).result
  exact ⟨val, rest⟩

end Client

end MVCC.DurableDevice
