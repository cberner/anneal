-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeRun

namespace MirView.Client

-- Both sides of each control are well typed. An omitted method, wrong
-- branch target, wrong actual or dropped owner cannot satisfy Matches,
-- even if that branch was absent from all the hand-written examples.
def arg : Place := ⟨1, []⟩

def exampleBody : Body :=
  ⟨⟨"read", 5⟩, 2, [2, 2, 2, 2], [[
    ⟨[.live 3, .assign ⟨0, []⟩ (.use (.copy arg) false)], .switch (.copy arg) [(0, 1)] 2⟩,
    ⟨[], .call ⟨"register", 7⟩ [.copy arg] 0 (some 2)⟩,
    ⟨[.dead 3], .drop arg 3 false⟩,
    ⟨[], .done⟩]]⟩

def projected (key : String) (target actual owner : Nat) : Flow.Body :=
  ⟨key, 2, [[
    ⟨[.bind 0 (.use (.read ⟨1, []⟩))], .switch (.read ⟨1, []⟩) [(0, target)] 2⟩,
    ⟨[], .call "register" [.read ⟨actual, []⟩] 0 (some 2)⟩,
    ⟨[], .drop ⟨owner, []⟩ 3⟩,
    ⟨[], .done⟩]]⟩

theorem aligned : project exampleBody = projected "read" 1 1 1 := rfl

theorem rejectStale : ¬Matches exampleBody "read" (projected "previous" 1 1 1) := by
  intro h
  have bad : "read" = "previous" := congrArg Flow.Body.path h.exactBody
  exact (by decide : "read" ≠ "previous") bad

def groups (b : Flow.Body) := b.blocks

theorem rejectBranch : ¬Matches exampleBody "read" (projected "read" 2 1 1) := by
  intro h
  have bad := congrArg groups h.exactBody
  cases bad

theorem rejectArgument : ¬Matches exampleBody "read" (projected "read" 1 2 1) := by
  intro h
  have bad := congrArg groups h.exactBody
  cases bad

theorem rejectDrop : ¬Matches exampleBody "read" (projected "read" 1 1 2) := by
  intro h
  have bad := congrArg groups h.exactBody
  cases bad

end MirView.Client
