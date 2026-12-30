-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedCalls
import WriterMemory

namespace MVCC.HeaderFrames
open MirEvidencePublishMir TypedCalls WriterMemory
variable {M : Type}

-- The final memory state, not a proposed version read back by the
-- caller, determines what the next acquisition can see. Every local
-- service implementation satisfying the primitive frame has the same
-- projection on the lock, visible header and unlock sequence.
def ResultOf (h : Header M) (v : Version M) (t : Call) (out : Result M) :=
  Flow.reply t.events = some out.error ∧
    Effect t relevant (step v) (initialState h) (fun z =>
      z.guard = .idle ∧ z.exposed = out.header ∧ z.releases = out.releases)

def Checks (h : Header M) (v : Version M) (b : MirView.Body) (ds : List Nat)
    (out : Result M) :=
  (∃ t, Uses b ds t) ∧ ∀ t, Uses b ds t → ResultOf h v t out

def deferred (h : Header M) (v : Version M) (io : Bool) : Result M :=
  if io then ⟨h, [], true⟩ else ⟨publish h v .deferred, [.deferred], false⟩

def Law :=
  ∀ (M : Type) (h : Header M) (v : Version M),
    (∀ io, Checks h v body_barrier [Slots.bit io] (deferred h v io)) ∧
    (∀ e two, Checks h v body_publish (Publication.failurePath two e) ⟨h, [], true⟩) ∧
    ∀ (cfg : Outcome.Policy) quick,
      Checks h v body_publish
        (Publication.choices cfg.shrink (quick || cfg.two) cfg.shrunk ++ [1])
        ⟨publish h v .immediate, [.immediate], false⟩

end MVCC.HeaderFrames
