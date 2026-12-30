-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DirectoryHeads

namespace MVCC.SideWrites
open Reclaim Isolation PublicMap
open GuardOps (State)

-- Reservations and system-only edits cannot write the writer's
-- directory or pending table. A call identifies an existing target
-- directly. An allocation instead pushes the new page on the ledger.
def Apart (f : File) (x : State) (w : Draft Rows) (p : Nat) :=
  ¬Reach (api f).config.links x.store (seed w.version.user.root) p ∧
    ∀ r, w.pending = some r → ¬Reach (api f).tableLinks x.store (seed r) p

inductive Run (f : File) (x : State) (s : ServiceOps.State) (w : Draft Rows) :
    Work → MemoryOps.State → Prop where
  | nil : Run f x s w x.work s.alloc
  | step {i b j t target} (past : Run f x s w i b)
      (call : MemoryOps.Call (api f).config i b j t target)
      (separate : ∀ p, target = some p ∨ j.ledger.members = p :: i.ledger.members →
        Apart f x w p) : Run f x s w j t

def Law := ∀ f x s w j t, Run f x s w j t →
    MemoryOps.Run (api f).config x.work s.alloc j t ∧
    (api f).privateFrame x.store j.disk.arena.store w.version.user.root w.pending

end MVCC.SideWrites
