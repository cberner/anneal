-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExtendGrid
import PageWord

namespace MVCC.ClaimGrid
open FileGrowth BitmapOps ExtendGrid

def geometry (f : Format) : AllocCells.Geometry :=
  ⟨f.size, (f.header + f.capacity) * f.size, f.header * f.size⟩

def key (p : M1.Page) : Spec.Page := ⟨p.region, p.index, p.order⟩

-- Account for the losing candidates as well as the winning
-- extent. Every bit covers physical base pages. The order of the
-- free block containing a position may change during the search.
def Positions (a b : Grid) (p : M1.Page) :=
  ∀ r i, available a r i ↔ available b r i ∨ RollbackOps.contains p r i

structure Located (f : Format) (x : Layout) (p : M1.Page) : Prop where
  endAt : last f p ≤ x.slots f
  region : p.region < x.count
  valid : (key p).valid
  fits : Buddy.Fits (geometry f).layout p
  limit : Buddy.stop (geometry f).layout p ≤ x.len f

structure Checked (f : Format) (x : Layout) (a b : Grid) (p : M1.Page) : Prop where
  located : Located f x p
  positions : Positions a b p
  free : Below f b (x.slots f)

def Law :=
  ∀ (f : Format) (x : Layout) a low p b, x.proper f → f.capacity ≤ 1048576 → x.count ≤ 1048576 →
    Below f a (x.slots f) → Reservation.Pick a low p b → Checked f x a b p

end MVCC.ClaimGrid
