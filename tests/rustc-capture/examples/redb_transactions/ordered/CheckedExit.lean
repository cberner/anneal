-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableRunSpec

namespace MVCC.CheckedExit
open Update Update.Machine EditCheck
open Trusted.MirSemantics Trusted.Framework

-- Observe the last top-level instruction, before the engine drops
-- the frame. The count is the visible position of that very state,
-- including when the caller publishes the same image twice.
def Observation {σ : Type} (t : Case σ) (out : Out) (n : Nat) :=
  (∃ read, Caller.ReturnSlot.Installed t.id t.e read ∧
    Caller.ReturnSlot.AtReturn t.id t.e read t.f t.q out) ∧
  Descent.Versioned.Counted t.e t.f t.q out t.visible n ∧
  t.saved out.callerMem = n

def Law :=
  ∀ σ (w : Worker σ) (m : Call.Method) init,
    Plan.Installed w.t.id w.t.e → m.inner.target = w.id →
    w.check m init = true →
    ∀ fuel out, Caller.invoke w.t.e w.t.f w.t.q fuel = some out →
      Observation w.t out w.q.requests.length

end MVCC.CheckedExit
