-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FileGrowth

namespace MVCC.GrowMath
open FileGrowth

def word := 18446744073709551616
def current (f : Format) (x : Layout) := x.slots f * f.size
def block (f : Format) (k : Nat) := 2 ^ k * f.size
def region (f : Format) := f.capacity * f.size
def portion (f : Format) (x : Layout) := x.tail * f.size

-- Follow the order of unsigned operations in grow, including the
-- addition before subtracting the trailing bytes in the extra case.
def bytes (f : Format) (x : Layout) (k : Nat) : Route → Nat
  | .first => max (current f x * 2) (current f x + block f k * 2)
  | .whole => current f x + region f
  | .fill => current f x + (region f - portion f x)
  | .extra => current f x + 2 * region f - portion f x

def Branch (f : Format) (x : Layout) (k : Nat) : Route → Prop
  | .first => x.full = 0
  | .whole => 0 < x.full ∧ x.tail = 0
  | .fill => 0 < x.full ∧ 0 < x.tail ∧ 2 * block f k < region f - portion f x
  | .extra => 0 < x.full ∧ 0 < x.tail ∧ region f - portion f x ≤ 2 * block f k

-- The maximum intermediate includes the part of the old region
-- subtracted after adding two full regions. The file length also
-- counts all the headers.
structure Input (f : Format) (x : Layout) (k : Nat) : Prop where
  positive : 0 < f.size
  proper : x.proper f
  fits : 2 ^ k ≤ f.capacity
  limit : current f x + 2 * region f < word
  file : (after f x k).len f < word

structure Bounds (f : Format) (x : Layout) (k : Nat) (r : Route) : Prop where
  request : block f k < word
  capacity : region f < word
  twice : 2 * block f k < word
  tail : portion f x ≤ region f
  single : r = .first → current f x * 2 < word
  singleAdd : current f x + block f k * 2 < word
  increment : current f x + region f < word
  fill : current f x + (region f - portion f x) < word
  double : 2 * region f < word
  sum : current f x + 2 * region f < word
  extra : portion f x ≤ current f x + 2 * region f

structure Checked (f : Format) (x : Layout) (k : Nat) (r : Route) : Prop where
  expanded : Expanded f x k
  path : Branch f x k r
  desired : bytes f x k r = target f x k * f.size
  bounds : Bounds f x k r

def Law :=
  ∀ f x k, Input f x k → Checked f x k (route f x k)

end MVCC.GrowMath
