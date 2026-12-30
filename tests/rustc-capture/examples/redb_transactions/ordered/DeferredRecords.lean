-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredCallsClient
import DeferredTurnsProof
import HeaderFramesProof
import SubmitCallsProof
import PostProof
import WriterPinsProof

namespace MVCC.DeferredCalls
open TypedCalls Outcome ReturnCode

theorem registration (more : Bool) (pin : Pin) :
    ∃ log, Flow.trace PublishMir.register (WriterPins.choices more pin) = some log := by
  rw [← Links.law.allPublishMir.link_register.events, WriterPins.linked]
  exact TypedCalls.bind (postLaw.1 pin more)

theorem pinRecord (more : Bool) (r : Deferred) : ∃ op, PinCall more r op := by
  cases r with
  | io | lookup => exact ⟨none, trivial⟩
  | register pin =>
    obtain ⟨_, proof⟩ := registration more pin
    obtain ⟨t, active⟩ := issue Links.law.allPublishMir.link_register proof
    exact ⟨some t, active⟩

theorem available (batch : DeferredTurns.Batch) (quick restore : Bool) (saved : Stored) (r : Deferred) :
    ∃ s, Bound batch quick restore saved s r := by
  obtain ⟨submit, all⟩ := SubmitCalls.available quick restore (route r)
  obtain ⟨item, dispatch⟩ := (DeferredTurns.law batch saved.data (branch r)).1
  obtain ⟨barrier, memory⟩ := ((HeaderFrames.law Unit (initialDB ()).header
    (latest (initialDB ()).header)).1 (io r)).1
  obtain ⟨pin, reg⟩ := pinRecord saved.more r
  exact ⟨⟨submit, item, barrier, pin⟩, memory, reg, dispatch, all⟩

end MVCC.DeferredCalls
