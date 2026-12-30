-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestPlan
import TakePlanClient
import RegionLimitsProof
import TakePlanProof

namespace MVCC.LowestPlan.Client
open TakePlan.Client (extra layout flat small valid)
open TakePlan (take)
open Buddy (whole)
open Pages (page)

def initialGrid := (take layout extra 0 0 flat).grid
def occupied := (take layout initialGrid 0 1 flat).grid
def restored := (MergePlan.free layout occupied (page 2)).grid
def tries : List Turn :=
  [⟨extra, 0, flat, .first, none⟩, ⟨initialGrid, 1, flat, .improve, some (page 2)⟩,
    ⟨restored, 2, flat, .miss, none⟩]

-- The plain operation returns page two. With alloc_lowest the next
-- order wins. The final probe misses. Return page zero after splitting
-- the retained pair, with pages one and two back on the free list.
theorem compared : Race layout extra 0 0 2 (whole 0 0 0) restored tries := by
  have picked : Race layout extra 0 0 0 (page 2) initialGrid [⟨extra, 0, flat, .first, none⟩] :=
    .first (i := 2) valid rfl
  have room := ((TakePlan.law layout extra 0 0 flat valid).2.1.reserved 2 rfl).2
  have next : TakePlan.Input layout initialGrid 0 flat :=
    small (by decide) (by decide) room.free
  have upper := ((TakePlan.law layout initialGrid 0 1 flat next).2.1.reserved 0 rfl).2
  have lower : RegionLimits.Valid layout occupied (page 2) := ⟨room.size, upper.free⟩
  have tail : TakePlan.Input layout restored 0 flat :=
    small (by decide) (by decide) (RegionLimits.law _ _ _ lower).2.1
  exact .miss (.improve (j := 0) picked (by decide) next rfl (by decide)) (by decide) tail rfl

def split := BitmapOps.put restored (page 1) false

theorem returned (law : Law) :
    Reservation.Pick extra true (page 0) split ∧
    BitmapOps.used split (page 1) = false ∧ BitmapOps.used split (page 2) = false :=
  ⟨((law.2.2 _ _ _ _ _ _ _ compared).2 split 0 (.divide .done)).2.2, rfl, rfl⟩

end MVCC.LowestPlan.Client
