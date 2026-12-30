-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionLimits
import RollbackOps

namespace MVCC.FreeOrder
open Pages BitmapOps MergePlan RollbackOps FileSpace

-- Interpret the same order bitmaps as alloc_inner. An unset bit at
-- order d represents one aligned block of 2^d pages. Outside the
-- current length a page has no bit to inspect at that order.
def block (r i d : Nat) : M1.Page := ⟨r, i / 2 ^ d, d⟩

def seek (a : Grid) (l : Region) (r i : Nat) : Nat → Nat → Option M1.Page
  | _, 0 => none
  | d, fuel + 1 =>
    let p := block r i d
    if p.index < l.width d then
      if used a p then seek a l r i (d + 1) fuel else some p
    else seek a l r i (d + 1) fuel

def find (a : Grid) (l : Region) (r i : Nat) := seek a l r i 0 (l.top + 1)

structure Valid (a : Grid) (l : Region) (r : Nat) (xs : Pool) : Prop where
  listed : BitmapPool.Lists a xs
  inside : RegionLimits.Contains l r a
  separate : xs.Pairwise M1.separate

def Law :=
  ∀ a l r xs, Valid a l r xs → ∀ i,
    (find a l r i = none ↔ ¬unused xs r i) ∧
    ∀ p, find a l r i = some p ↔ p ∈ xs ∧ contains p r i

end MVCC.FreeOrder
