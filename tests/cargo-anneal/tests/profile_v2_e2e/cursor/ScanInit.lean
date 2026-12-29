-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanRangeSpec
import ScanSeekRun

namespace Scan
open Spec

variable {w : World} {p q : Page} {x : Focus} {past done : List Page}
variable {a b : Endpoint Bytes} {oppositeSide : Data} {path : List Frame}

-- A helper returning Result either supplies a new usable range or
-- passes the same storage error back to the still unlatched caller.
def Response (w : World) (m : Method) (input : Data) (args : List Data)
    (past : List Page) (value output : Data) :=
  let vs := Data.mutable input :: args
  (∃ done, Trace w m vs (.live past) (.live done) (ok value) [output]) ∨
    ∃ done q, ∃ s : Slots, w.allow done q = false ∧
      Trace w m vs (.live past) (.failed done q) (err (.failure q)) [s.value false]

def oriented (d : Side) (p a b own other : Data) :=
  range p a b (selected d own other) (selected d other own) false

def endpoint (d : Side) (a b : Endpoint Bytes) :=
  match d with
  | .front => lower a
  | .back => upper b

def state (d : Side) (p : Page) (a b : Endpoint Bytes) (own other : Data) :=
  oriented d (present (.number p)) (bound a) (bound b) own other

private theorem init_front
    (seek : Trace w .seek [.mutable (fresh p), gap (lower a)]
      (.live past) (.live done) (ok unit) [cursor p x]) :
    Trace w .initSide [.mutable (state .front p a b pending oppositeSide), side .front]
      (.live past) (.live done) (ok unit)
      [state .front p a b (active (cursor p x)) oppositeSide] := by
  have read := read_slot (w := w) (log := .live past) .front (present (.number p))
    (bound a) (bound b) pending oppositeSide
  have write := slot_mut (w := w) (log := .live done) .front (present (.number p))
    (bound a) (bound b) pending oppositeSide
  cases a <;> exact .call read rfl (.call (new_cursor p) rfl
    (.call seek rfl (.call write rfl (.done rfl))))

private theorem init_back
    (seek : Trace w .seek [.mutable (fresh p), gap (upper b)]
      (.live past) (.live done) (ok unit) [cursor p x]) :
    Trace w .initSide [.mutable (state .back p a b pending oppositeSide), side .back]
      (.live past) (.live done) (ok unit)
      [state .back p a b (active (cursor p x)) oppositeSide] := by
  have read := read_slot (w := w) (log := .live past) .back (present (.number p))
    (bound a) (bound b) oppositeSide pending
  have write := slot_mut (w := w) (log := .live done) .back (present (.number p))
    (bound a) (bound b) oppositeSide pending
  cases b <;> exact .call read rfl (.call (new_cursor p) rfl
    (.call seek rfl (.call write rfl (.done rfl))))

private theorem init_front_error
    (seek : Trace w .seek [.mutable (fresh p), gap (lower a)]
      (.live past) (.failed done q) (err (.failure q)) [cursorValue p path absent true]) :
    let v := state .front p a b pending oppositeSide
    Trace w .initSide [.mutable v, side .front]
      (.live past) (.failed done q) (err (.failure q)) [v] := by
  have read := read_slot (w := w) (log := .live past) .front (present (.number p))
    (bound a) (bound b) pending oppositeSide
  cases a <;> exact .call read rfl (.call (new_cursor p) rfl
    (.call seek rfl (.done rfl)))

private theorem init_back_error
    (seek : Trace w .seek [.mutable (fresh p), gap (upper b)]
      (.live past) (.failed done q) (err (.failure q)) [cursorValue p path absent true]) :
    let v := state .back p a b pending oppositeSide
    Trace w .initSide [.mutable v, side .back]
      (.live past) (.failed done q) (err (.failure q)) [v] := by
  have read := read_slot (w := w) (log := .live past) .back (present (.number p))
    (bound a) (bound b) oppositeSide pending
  cases b <;> exact .call read rfl (.call (new_cursor p) rfl
    (.call seek rfl (.done rfl)))

theorem prepare_failed (d : Side) (other : Data)
    (proof : Trace w .seek [.mutable (fresh p), gap (endpoint d a b)]
      (.live past) (.failed done q) (err (.failure q)) [cursorValue p path absent true]) :
    let v := state d p a b pending other
    Trace w .prepare [.mutable v, side d] (.live past) (.failed done q)
      (err (.failure q)) [v] := by
  let root := present (.number p)
  cases d with
  | front =>
    have call := init_front_error (a := a) (b := b) (oppositeSide := other) proof
    exact .call (read_slot .front root (bound a) (bound b) pending other) rfl
      (.call call rfl (.done rfl))
  | back =>
    have call := init_back_error (a := a) (b := b) (oppositeSide := other) proof
    exact .call (read_slot .back root (bound a) (bound b) other pending) rfl
      (.call call rfl (.done rfl))

theorem prepare_new (d : Side) (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (down : Down w (endpoint d a b) p x)
    (depth : x.path.length ≤ 128) (other : Data) (past : List Page) :
    Response w .prepare (state d p a b pending other) [side d] past
      (.bits 1) (state d p a b (active (cursor p x)) other) := by
  let root := present (.number p)
  let v := active (cursor p x)
  cases seek_to width down depth past [] absent false with
  | inl ok =>
    let ⟨done, proof⟩ := ok
    left
    refine ⟨done, ?_⟩
    cases d with
    | front =>
      have call := init_front (b := b) (oppositeSide := other) (a := a) proof
      exact .call (read_slot .front root (bound a) (bound b) pending other) rfl
        (.call call rfl (.call (read_slot .front root (bound a) (bound b) v other)
          rfl (.call (read_active (cursor p x)) rfl (.done rfl))))
    | back =>
      have call := init_back (a := a) (oppositeSide := other) (b := b) proof
      exact .call (read_slot .back root (bound a) (bound b) other pending) rfl
        (.call call rfl (.call (read_slot .back root (bound a) (bound b) other v)
          rfl (.call (read_active (cursor p x)) rfl (.done rfl))))
  | inr fail =>
    let ⟨done, q, path, no, proof⟩ := fail
    let s : Slots := ⟨root, bound a, bound b,
      selected d pending other, selected d other pending⟩
    exact .inr ⟨done, q, s, no, prepare_failed (a := a) (b := b) d other proof⟩

theorem prepare_active (d : Side) (p : Page) (a b : Endpoint Bytes)
    (x : Focus) (other : Data) (past : List Page) :
    let v := state d p a b (active (cursor p x)) other
    Response w .prepare v [side d] past (.bits 1) v := by
  let root := present (.number p)
  let v := active (cursor p x)
  left
  refine ⟨past, ?_⟩
  cases d with
  | front =>
    have read := read_slot (w := w) (log := .live past) .front root (bound a) (bound b) v other
    exact .call read rfl (.call read rfl
      (.call (read_active (cursor p x)) rfl (.done rfl)))
  | back =>
    have read := read_slot (w := w) (log := .live past) .back root (bound a) (bound b) other v
    exact .call read rfl (.call read rfl
      (.call (read_active (cursor p x)) rfl (.done rfl)))

theorem prepare_closed (d : Side) (a b : Endpoint Bytes) (past : List Page) :
    let v := closed (bound a) (bound b)
    Trace w .prepare [.mutable v, side d] (.live past) (.live past)
      (ok (.bits 0)) [v] := by
  have read := read_slot (w := w) (log := .live past) d absent (bound a) (bound b)
    exhausted exhausted
  cases d <;> exact .call read rfl (.call read rfl
    (.call read_exhausted rfl (.done rfl)))

theorem prepare {t : View} {h : Nat} {l r : List Entry} {own : End}
    (d : Side) (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth) (depth : h ≤ 128)
    (tree : WellFormedTree w.cfg w.store h t) (rows : t.rows = l ++ r)
    (sideGap : Holds w.cfg w.store w.cmp h t (endpoint d a b) l r own)
    (other : Data) (past : List Page) :
    ∃ x, AtGap w.cfg w.store h t x l r ∧
      Response w .prepare (state d t.root a b (slot t.root own) other)
        [side d] past (.bits 1) (state d t.root a b (active (cursor t.root x)) other) := by
  cases own with
  | pending =>
    let ⟨x, path, down⟩ := seek_cut ord route tree rows
      (g := endpoint d a b) sideGap
    have short : x.path.length ≤ 128 := by rw [path.length]; exact depth
    exact ⟨x, path, prepare_new d width down short other past⟩
  | active x => exact ⟨x, sideGap, prepare_active d t.root a b x other past⟩

end Scan
