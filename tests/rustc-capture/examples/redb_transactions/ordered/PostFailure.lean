-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostFrames
import PostCode

namespace MVCC.PostFailure
open TypedCalls PostFrames MirEvidenceCommitMir

-- A service error may follow a nonempty prefix of releases. Replay
-- those callbacks and resume with their actual flag. The error arm
-- never tests the flag or enters the second memory call.
structure Bound (bounded : Bool) (released : List Nat) (s : Stack) : Prop where
  cut : enter bounded = .stopped 16 s.before.log s.before.env
  order : s.calls.map Visit.page = released
  callbacks : ∀ v, v ∈ s.calls → Uses body_afterRelease [0] v.call
  path : s.resumed.path = [1, 1]
  run : resume s.before.env s.flag s.resumed.path = s.resumed.exit

structure Seen (bounded : Bool) (released : List Nat) (s : Stack) : Prop where
  calls : ∀ v, v ∈ s.calls → Fired v
  flag : s.flag = .lit (Slots.bit (!released.isEmpty))
  log : ReturnCode.extractError bounded = some s.events
  error : ReturnCode.inspect s.events = some ReturnCode.before

def Law :=
  ∀ bounded released,
    (∃ s, Bound bounded released s) ∧
    ∀ s, Bound bounded released s → Seen bounded released s

end MVCC.PostFailure
