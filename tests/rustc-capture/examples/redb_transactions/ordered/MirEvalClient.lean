-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MirEval
import NativeClient

namespace MVCC.MirEval.Client
open ControllerPath MirView.Client

-- Only the registration call changes this counter. Both paths must
-- finish the final drop and return, even if no counter update remains.
def counter (arg : Nat) : Device Nat :=
  ⟨fun _ _ => some arg, fun _ op n =>
    match op with
    | .edge (.call _ _ _ _) => some (n + 1)
    | _ => some n⟩

def outcome (arg fuel : Nat) :=
  (run (counter arg) exampleBody fuel (some 0) 7).map
    fun r => (r.1.map Visit.pc, r.2)

example : outcome 0 4 = some ([0, 1, 2, 3], 8) := rfl
example : outcome 0 3 = none := rfl
example : outcome 1 3 = some ([0, 2, 3], 7) := rfl
example : outcome 1 2 = none := rfl

end MVCC.MirEval.Client
