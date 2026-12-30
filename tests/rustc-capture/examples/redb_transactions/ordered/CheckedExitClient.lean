-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CheckedExit

namespace MVCC.CheckedExit.Client
open Update Update.Machine EditCheck

-- No count supplied by the service at an earlier call can stand in
-- for the publication position at the actual return.
theorem observed {σ : Type} {w : Worker σ} {m : Call.Method} {init fuel out}
    (law : Law) (live : Plan.Installed w.t.id w.t.e) (target : m.inner.target = w.id)
    (done : Caller.invoke w.t.e w.t.f w.t.q fuel = some out)
    (ok : w.check m init = true) :
    ∃ z, w.t.e.tick z = .done (.returned out) ∧
      w.t.visible z = w.t.saved out.callerMem := by
  obtain ⟨⟨_, _, x, z, boot, past, _, _, _, last⟩, count, saved⟩ :=
    law σ w m init live target ok fuel out done
  exact ⟨z, last, (count x z boot past last).2.trans saved.symm⟩

theorem invalid {σ : Type} {w : Worker σ} {m : Call.Method} {init fuel out}
    (law : Law) (live : Plan.Installed w.t.id w.t.e) (target : m.inner.target = w.id)
    (done : Caller.invoke w.t.e w.t.f w.t.q fuel = some out)
    (bad : w.t.saved out.callerMem ≠ w.q.requests.length) :
    w.check m init ≠ true := by
  intro success
  exact bad (law σ w m init live target success fuel out done).2.2

end MVCC.CheckedExit.Client
