-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RecycleRunClient
import SpanRunProof

namespace MVCC.RecycleRun
open Pages AllocCells DeviceCall
open Buddy (address stop)

private theorem passes (g : Geometry) (p k : Nat) (width : SpanRun.Checked g.layout p) :
    Passes (request g p k) 20 := by
  let q := page p
  let a := address g.layout q
  let n := stop g.layout q - a
  have same :
      [Effect.unlock, .cancel a n, .invalidate a n, .address p g.layout,
        .mark q.region k, .free q.region q.index q.order, .untrack p] = effects g p k := by
    have eq : n = capacity g.size p := width.bytes
    rw [eq]
    rfl
  exact ⟨rfl, same, True.intro, Nat.le_add_right _ _⟩

theorem law : Law := by
  intro g p fits k
  have width := SpanRun.law g.layout p fits.valid.2.1 fits.limit
  have bound : stop g.layout (page p) - address g.layout (page p) < SpanRun.word :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) fits.limit
  rw [width.bytes] at bound
  exact ⟨DeviceCall.law _ _ _ Links.law.allBuddyMir.link_releaseHelper _ (passes g p k width),
    width, bound, width.disjoint fits.fits⟩

end MVCC.RecycleRun
