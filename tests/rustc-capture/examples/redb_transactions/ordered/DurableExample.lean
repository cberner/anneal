-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableLive
import PublicSnapshot

namespace MVCC.DurableExample
open Isolation PublicMap
open GuardOps (State)

inductive Case where
  | disk
  | later
  | done

def cfg : Outcome.Policy := ⟨none, false, false, fun h => by cases h⟩

def Case.path : Case → DurableCalls.Path
  | .disk => .disk ⟨cfg, .disk2, trivial⟩
  | .later => .write cfg (.extract false)
  | .done => .write cfg (.empty false)

def Case.now : Case → Nat
  | .disk => 0
  | _ => 1

def Case.failed : Case → Bool
  | .done => false
  | _ => true

-- Hold the same reader and submit the same prepared trees in all
-- three runs. Only the storage replies and their consequences vary.
def Law :=
  ∃ f pool bits x s flush,
    let source := World.empty ([] : Rows) pool
    let start := PhysicalDriver.initial bits pool
    Start f pool bits ∧
    PublicDriver.Run f source.acquire start [.client .start] x s RangeLog.blank RangeLog.blank ∧
    ∀ c : Case, ∃ stack y t,
      let a := DurableLive.Input.mk flush stack
      DurableLive.Legal f x s a y t ∧ DurableLive.Derived f x s a y t [] c.path ∧
      y.now = c.now ∧ y.db.invalid = c.failed ∧
      PublicSnapshot.Survives f source start [.client .start, a.event c.path] y t
        source.db.readers.first source.current.user RangeLog.blank RangeLog.blank

end MVCC.DurableExample
