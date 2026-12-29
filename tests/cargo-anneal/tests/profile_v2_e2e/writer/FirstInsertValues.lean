-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstInsertStorage
import ForwardMapSpec

namespace FirstInsert
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete
open WriterPage (page)

variable (fixed : Bool)

def request := Grow.singleton page spare (key fixed) (value fixed)
noncomputable def schedule : Schedule :=
  ⟨Direct.spawn (c fixed) page (key fixed) (value fixed) (image fixed),
    [], [], none, [], [request fixed]⟩
noncomputable def method := Call.put fixed (c fixed) absent (key fixed) (value fixed)
noncomputable def init :=
  Grow.initial (c fixed) (.bytes (key fixed)) (.bytes (value fixed)) absent
noncomputable def body :=
  if fixed then Direct.Calls.insertWord else Direct.Calls.insertBytes

def memory (s : State) : CallerMemory := ⟨s.mem.allocations⟩

-- The mutable grant for a singleton or an in-place overwrite
-- names the page at allocation 14 for as long as the loan is live.
noncomputable def grantPages : Memory.Pages :=
  { EmptyEdit.closed with
    writable := fun cm h => do
      if WriterPage.token 48 2 h then
        some (page, ← Memory.buffer cm (EmptyEdit.ptr 14) 64)
      else none }

end FirstInsert
