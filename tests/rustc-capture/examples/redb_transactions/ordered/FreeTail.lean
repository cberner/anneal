-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FreeOrder

namespace MVCC.FreeTail
open BitmapOps MergePlan RollbackOps FileSpace

-- Revisit the order bitmaps at the preceding page, skipping the
-- entire block just counted. At position zero terminate without
-- looking up another order. There are at most l.pages successes.
def collect (a : Grid) (l : Region) (r : Nat) : Nat → Nat → List M1.Page
  | 0, _ | _, 0 => []
  | fuel + 1, i + 1 =>
    match FreeOrder.find a l r i with
    | none => []
    | some p => p :: collect a l r fuel (i + 1 - 2 ^ p.order)

def blocks (a : Grid) (l : Region) (r : Nat) := collect a l r l.pages l.pages

def count : List M1.Page → Nat
  | [] => 0
  | p :: ps => 2 ^ p.order + count ps

inductive Scan (a : Grid) (l : Region) (r : Nat) : Nat → List M1.Page → Prop where
  | empty : Scan a l r 0 []
  | stop {i} (miss : FreeOrder.find a l r i = none) : Scan a l r (i + 1) []
  | next {i p ps} (hit : FreeOrder.find a l r i = some p) (aligned : p.stop = i + 1)
      (more : Scan a l r p.start ps) : Scan a l r (i + 1) (p :: ps)

-- The first excluded position is either a busy page or the
-- beginning of the region. All later positions are available.
def Exact (xs : Pool) (r width n : Nat) :=
  ∃ start, width = start + n ∧ (start = 0 ∨ ¬unused xs r (start - 1)) ∧
    ∀ i, start ≤ i → i < width → unused xs r i

def Law :=
  ∀ a l r xs, FreeOrder.Valid a l r xs →
    let ps := blocks a l r
    Scan a l r l.pages ps ∧ Exact xs r l.pages (count ps) ∧
      ∀ ns, Scan a l r l.pages ns → ns = ps

end MVCC.FreeTail
