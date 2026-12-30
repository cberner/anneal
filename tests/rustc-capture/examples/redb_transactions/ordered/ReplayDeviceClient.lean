-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplayDevice
import MirEvalClient

namespace MVCC.ReplayDevice.Client
open MirView.Client MirEval

def service (delta : Nat) (s : Nat) : Flow.Event → Option Nat
  | .call 1 "register" [.input 1] => some (s + delta)
  | _ => some s

def monitored (arg delta : Nat) :=
  run (lift (MirEval.Client.counter arg) id (service delta)) exampleBody 4
    (some 0) (start 7)

example : (monitored 0 1).map (fun r => r.2.data) = some 8 := rfl
example : (monitored 0 0).isSome = false := rfl
example : (monitored 1 0).map (fun r => r.2.data) = some 7 := rfl

-- A later assignment could undo this change to the observed state.
-- Even a single lost update on a hidden instruction must be refused.
def noisy : Device Nat :=
  ⟨fun _ _ => some 1, fun _ op n =>
    match op with
    | .statement (.live _) => some (n + 1)
    | .statement (.dead _) => some (n - 1)
    | _ => some n⟩

example : (run noisy exampleBody 4 (some 0) 7).map Prod.snd = some 7 := rfl
example : (run (lift noisy id (service 0)) exampleBody 4 (some 0) (start 7)).isSome =
    false := rfl

end MVCC.ReplayDevice.Client
