-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedSteps
import ReturnCode

namespace MVCC.WorkerTrace
open Flow TypedCalls ReturnCode

-- Keep the calls that determine visibility even outside their usual
-- blocks. For the result keep the try and failure edges of the memory,
-- lookup, registration and post-commit branches. Work in the iterator
-- loops has its own projection. A result recognized in this sublist
-- must be the result of the full trace.
def signals (name : String) :=
  name == PublishMir.publish.path || name == PublishMir.barrier.path ||
    name == CommitMir.epilogue.path || name == StartMir.reserve.path

def tested (pc : Nat) := [56, 69, 74, 77, 111].contains pc

def keep : Event → Bool
  | .call i name _ =>
    signals name || name == "core::ops::FromResidual::from_residual" ||
      (name == "core::ops::Try::branch" && tested i)
  | .branch (.tag (.result i)) 1 => tested i
  | .returned _ => true
  | _ => false

def Law :=
  ∀ (t : Call) report, inspect (t.events.filter keep) = some report →
    inspect t.events = some report

end MVCC.WorkerTrace
