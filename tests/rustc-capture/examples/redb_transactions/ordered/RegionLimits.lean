-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergePlan

namespace MVCC.RegionLimits
open MergePlan BitmapOps

-- A single header applies to every order bitmap of this region.
-- Outside the current layout the leaf planes have no unset bits.
def Contains (r : Region) (region : Nat) (a : Grid) :=
  ∀ q : M1.Page, q.region = region → used a q = false → Fits r q

structure Valid (r : Region) (a : Grid) (p : M1.Page) : Prop where
  size : Fits r p
  free : Contains r p.region a

def Law :=
  ∀ r a p, Valid r a p →
    let out := MergePlan.free r a p
    Fits r out.block ∧ Contains r p.region out.grid ∧
    used out.grid (Buddy.buddy out.block) = true ∧
    ∀ other, Valid other a p →
      let second := MergePlan.free other a p
      second.block = out.block ∧ second.grid = out.grid

end MVCC.RegionLimits
