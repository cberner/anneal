-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutFlushSpec
import MutNeighborSpec

namespace MutCursor
open Spec
open Scan (Data flag query)

def Typed (a : Profile) (e : Entry) :=
  Point.typed a.fixed e.1 ∧ Point.typed a.fixed e.2

def descending : Side → Bool
  | .left => false
  | .right => true

def writing : Bool → Method
  | false => .ascending
  | true => .descending

def extendRun (desc : Bool) (xs : List Entry) (e : Entry) :=
  if desc then e :: xs else xs ++ [e]

def threshold : Nat := 1048576

-- A newly opened run can already contain a large prefix. Once an
-- insertion succeeds, only a buffer below the byte limit can remain.
structure Window (a : Profile) (i : Image) (h : Home) (desc : Bool)
    (xs : List Entry) : Prop where
  valid : Valid a i
  anchored : Anchored a i h
  sorted : ordered a.cfg (h.live desc xs).rows
  encoded : ∀ e, e ∈ (h.live desc xs).rows → Typed a e
  room : xs = [] ∨ size (h.live desc xs).buffer < threshold

-- Match either capture of rejects against the same request. The
-- projection of the buffer retains the two encoded slices per entry.
def compareEvent (s : InsertRun.State) (k : Bytes) (refused : Bool) : Event :=
  ⟨.rejects, [.shared (payload s), query k], flag refused, []⟩

def Decision (a : Profile) (s : InsertRun.State) (k : Bytes) (refused : Bool) :=
  (∀ tb out, InsertRun.Rejects (InsertRun.program tb) a.fixed s k out ↔ out = refused) ∧
  (refused = false ↔ InsertRun.Between a.cfg s k) ∧
  (lookup k s.rows ≠ none → refused = true)

def Added (a : Profile) (i : Image) (h : Home) (desc : Bool)
    (xs : List Entry) (e : Entry) :=
  let s := h.live desc xs
  let next := extendRun desc xs e
  let t := h.live desc next
  InsertRun.Inserted a.cfg s e ∧ t = s.push e ∧ Pending a i h desc next ∧
  next.length = xs.length + 1 ∧ next.length < 2 ^ 64 ∧
  size t.buffer = size s.buffer + (e.1.length + e.2.length) ∧
  (size t.buffer < threshold → Window a i h desc next)

def afterRefusal (i : Image) (h : Home) (desc : Bool) (xs : List Entry) :=
  match xs with
  | [] => clean i.root h.pos
  | _ :: _ => h.cursor i desc xs

-- At call boundaries a buffered run contains at least one accepted
-- entry. After removal there is a saved key instead of a stale path.
-- All three representations name the entire logical split.
inductive Ready (a : Profile) (i : Image) :
    State → List Entry → List Entry → Prop where
  | resting {pos l r} (valid : Valid a i) (path : At a i pos l r) :
    Ready a i (clean i.root pos) l r
  | postponed {k l r} (valid : Valid a i) (rows : i.rows = l ++ r)
      (cut : Scan.Cut a.cmp (.before k) l r) :
    Ready a i (reseeking i.root k) l r
  | waiting {h desc xs} (w : Window a i h desc xs) (has : xs ≠ []) :
    Ready a i (h.cursor i desc xs) (h.live desc xs).before (h.live desc xs).after

end MutCursor
