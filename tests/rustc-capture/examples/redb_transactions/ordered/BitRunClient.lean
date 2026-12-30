-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitRun
import TakePlanClient

namespace MVCC.BitRun.Client
open ControllerPath MirEvidenceBuddyMir TakePlan.Client

def execute (result : Option Nat) :=
  MirEval.run (ReplayDevice.lift (device result) phase (monitor result)) body_takeBit
    6 (some 0) (ReplayDevice.start begin)

theorem returned (result : Option Nat) :
    (execute result).map (fun r =>
      (decisions r.1, r.2.data.reply, r.2.data.written, phase r.2.data)) =
      some (path result, some result, result, if result.isSome then 2 else 1) := by
  cases result <;> rfl

-- A fresh miss path cannot witness a search that found page 2.
theorem wrongPath (t : TypedCalls.Call) (miss : TypedCalls.Uses body_takeBit [1] t)
    (found : Seen extra 0 0 flat t) : False := by
  obtain ⟨vs, s, seen⟩ := found
  have eq := miss.2.symm.trans (seen.checked.used.2.trans seen.choices)
  have different : [1] = [0] := eq
  cases different

example : monitor (some 2) 1 (.call 4 "set" [.input 1, Flow.payload 1]) = some 2 := rfl
example : monitor (some 2) 1 (.call 4 "set" [.input 1, Flow.payload 0]) = none := rfl

end MVCC.BitRun.Client
