-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestPlan

namespace MVCC.LowestExtent
open BitmapOps
open LowestPlan (Race)
open MergePlan (Region)

-- Consider exactly the free blocks that can supply the request by
-- taking the block itself or splitting. A lower order is too small.
def Eligible (z d : Nat) (p : M1.Page) := p.region = z ∧ d ≤ p.order

def Available (a : Grid) (z d address : Nat) :=
  ∃ p, Eligible z d p ∧ used a p = false ∧ p.start ≤ address

-- Relate the chosen grant and all later free blocks to the input
-- grid. Any strictly better choice must still be free above the last
-- probed order, possibly as part of a larger coalesced block.
def Sources (a : Grid) (z d : Nat) (b : Grid) :=
  ∀ p, Eligible z d p → used b p = false → Available a z d p.start

structure Progress (a : Grid) (z d n : Nat) (p : M1.Page) (b : Grid) : Prop where
  best : Available a z d p.start
  free : Sources a z d b
  remaining : ∀ x, Available a z d x → p.start ≤ x ∨ Available b z (n + 1) x

-- Compare the physical address with all available extents of the
-- original region. The result is independent of bitmap depth, losing
-- candidates and the order at which the minimum was reached.
def Law :=
  ∀ r a z d n p b ts, Race r a z d n p b ts →
    Progress a z d n p b ∧
    (n = r.top →
      (∀ x, Available a z d x ↔ p.start ≤ x) ∧
      (∃ q, Eligible z d q ∧ used a q = false ∧ q.start = p.start) ∧
      ∀ s u c vs, Race s a z d s.top u c vs → LowestPlan.index d u = LowestPlan.index d p)

end MVCC.LowestExtent
