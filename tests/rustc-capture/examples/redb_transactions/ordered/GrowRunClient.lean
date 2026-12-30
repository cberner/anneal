-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowRun
import DeviceCallClient

namespace MVCC.GrowRun.Client
open FileGrowth GrowOps DeviceCall

-- Both errors leave the in-memory header and region allocators
-- untouched. Only failure at sync_file follows a successful resize.
theorem sync (law : Law) {f x k} (ok : Fits f x k)
    {M} (i : Invocation M State) (began : Started (request f x k (some .sync)) i) :
    (i.view.read i.input.after).effects = [.sync, .resize ((after f x k).len f),
      .calculate (target f x k * f.size) f] ∧
    ¬ Started (request f x k (some .resize)) i := by
  obtain ⟨result, calls, _⟩ :=
    DeviceCall.Client.outcome (law _ _ _ ok (some .sync)) began
  refine ⟨calls, ?_⟩
  intro changed
  have other := DeviceCall.Client.outcome (law _ _ _ ok (some .resize)) changed
  cases result.symm.trans other.1

private def sample : Format := ⟨4096, 1024, 1⟩

theorem last : Fits sample ⟨1048575, 0⟩ 0 :=
  ⟨⟨by decide, ⟨by decide, by decide⟩, by decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide⟩

theorem beyond : ¬ Fits sample ⟨1048576, 0⟩ 0 :=
  fun input => absurd input.regions (by decide)

end MVCC.GrowRun.Client
