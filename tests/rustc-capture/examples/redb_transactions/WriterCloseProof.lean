-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterClose
import WriterAbortProof
import PostProof

namespace MVCC.WriterClose

open Writers WriterAbort Outcome

def adopts (failed : Bool) : Request → Bool
  | .write _ _ => true
  | .barrier _ _ => !failed
  | _ => false

theorem disposition (q r failed : Bool) (req : Request) :
    adopted q r failed req = some (adopts failed req) := by
  cases req with
  | write cfg sweep => cases sweep <;> cases failed <;> rfl
  | barrier stored result => cases q <;> cases r <;> cases failed <;> rfl
  | _ => rfl

theorem discarded (created : Created) (a : Bool) :
    (keep created a).bind dropCreated = some (if a then [] else created) := by
  cases a with
  | true => rfl
  | false => exact retires _

theorem left (req : Request) (created : Created) :
    (if adopts (invalidate req.expected) req then [] else created) =
      released created req.expected := by
  cases req with
  | barrier _ result =>
    cases result with
    | register pin => cases pin <;> rfl
    | _ => rfl
  | write _ sweep =>
    cases sweep with
    | freed _ _ _ job =>
      cases job with
      | save _ io _ _ => cases io <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem law : Law := by
  intro quick restore created req failed
  unfold cleanup
  rw [ReturnCode.answerLaw.1, Option.bind_some, disposition, Option.bind_some]
  change (keep created (adopts failed req)).bind
    (Option.map (Closed.mk failed failed) ∘ dropCreated) = _
  rw [← Option.map_bind, discarded, left]
  rfl

end MVCC.WriterClose
