-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapOps

namespace MVCC.BitmapSearch
open BitmapOps

-- Record the internal levels from the leaf towards the root. Each
-- parent bit reports fullness of exactly one word below it. Unused
-- bits stay set, including all words beyond the one at the root.
def Summary (a upper : Plane) :=
  ∀ i, atBit upper i = false ↔ ∃ j, j / 64 = i ∧ atBit a j = false

def Packed : Plane → List Plane → Prop
  | a, [] => ∀ i, atBit a i = false → i < 64
  | a, p :: ps => Summary a p ∧ Packed p ps

def root : Plane → List Plane → Plane
  | a, [] => a
  | _, p :: ps => root p ps

-- BtreeBitmap::find_first_unset can return None on the root probe.
-- On later levels the Rust method unwraps the result. Check that
-- every word reached by such an unwrap has a free bit.
def search : Plane → List Plane → Option Nat
  | a, [] => fromWord a 0
  | a, p :: ps => (search p ps).bind (fromWord a)

inductive Checked : Plane → List Plane → Option Nat → Prop where
  | first (a : Plane) : Checked a [] (fromWord a 0)
  | none {a p ps} (stop : Checked p ps none) : Checked a (p :: ps) none
  | step {a p ps i j} (above : Checked p ps (some i)) (got : fromWord a i = some j) :
    Checked a (p :: ps) (some j)

def Law :=
  ∀ a ps, Packed a ps →
    search a ps = descend a 0 ps.reverse ∧
    Checked a ps (search a ps) ∧
    (search a ps = none ↔ fromWord (root a ps) 0 = none) ∧
    (search a ps = none ↔ ∀ i, atBit a i = true) ∧
    ∀ j, search a ps = some j ↔ atBit a j = false ∧
      ∀ i, atBit a i = false → j ≤ i

end MVCC.BitmapSearch
