-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimLive
import PublicSnapshot

namespace MVCC.TrimExample
open Isolation PublicMap TrimPolicy

def full : Layout := ⟨0, 2, 2, 1⟩
def kept : Layout := ⟨0, 1, 2, 1⟩

def turn := TrimTurns.Loop.more false (.part false true) (.zero false (.part false true))

def attempt (call : TypedCalls.Call) (fail : Bool) : TrimLive.Attempt :=
  if fail then ⟨some true, false, some (turn, call), .disk .resize, rfl⟩
  else ⟨some true, false, some (turn, call), .write (.empty false), trivial⟩

-- Both calls start from the same acquisition and use the same
-- allocator, loop record and system flush. A failed resize retains
-- both old slots, even though both allocators already lost page 1.
def Law :=
  ∃ f pool bits x s flush z call,
    let source := World.empty ([] : Rows) pool
    let start := PhysicalDriver.initial bits pool
    Start f pool bits ∧
    PublicDriver.Run f source.acquire start [.client .start] x s RangeLog.blank RangeLog.blank ∧
    ∀ fail : Bool, ∃ stack y t,
      let a := DurableLive.Input.mk flush stack
      let b := attempt call fail
      TrimLive.Legal f x s a z full kept b [] y t ∧
      TrimLive.Derived f x s a z full kept b [] y t ∧
      FileSpace.unused z.alloc.free 0 1 ∧ ¬FileSpace.unused t.alloc.free 0 1 ∧
      FileSpace.unused t.alloc.free 0 0 ∧
      y.now = (if fail then 0 else 1) ∧ y.db.invalid = fail ∧
      PublicSnapshot.Survives f source start [.client .start, a.event b.route] y t
        source.db.readers.first source.current.user RangeLog.blank RangeLog.blank

end MVCC.TrimExample
