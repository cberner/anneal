-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionBuild
import DeviceCallClient

namespace MVCC.RegionBuild.Client
open LayoutOps DeviceCall

-- A page-sized request cannot create a two-page trailing region.
theorem one (law : Law) {f x} (ok : LayoutMath.Input f x) (room : 1 < f.capacity)
    {M} (i : Invocation M State) (begin : Started (portion f 1) i) :
    (i.view.read i.input.after).get 0 ≠ .row (part f 2) := by
  have valid := ((law _ _ ok).partialRow 1 (by decide) room).constructed
  have got := DeviceCall.Client.outcome valid begin
  intro wrong
  have eq := Cell.row.inj (got.1.symm.trans wrong)
  cases congrArg Region.pages eq

end MVCC.RegionBuild.Client
