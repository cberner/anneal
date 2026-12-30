-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StagedEdits
import FinalRoots

namespace MVCC.WriteDirectory
open Reclaim Isolation PublicMap FinalRoots TreeStorage
open GuardOps (State)
open OrderedTrees (Directory)

-- No write is needed with no pending update, or when the table
-- already has exactly this binding. Otherwise finalize the data
-- pages and insert the new descriptor with the ordered map caller.
inductive UpdateRoot (f : File) (x : State) (w : Draft Rows) (s : ServiceOps.State) :
    Root → Option Root → Work → MemoryOps.State → Prop where
  | skip (same : w.pending = none ∨
      w.pending = (api f).resolve x.store w.version.user.root) :
    UpdateRoot f x w s w.version.user.root
      ((api f).resolve x.store w.version.user.root) x.work s.alloc
  | insert {staged i e result v j y} (sum : BitVec 128)
      (pending : w.pending = some staged) (hash : ChecksumWrites.Run f x.work s.alloc i)
      (step : TableEvents.Call f i s.alloc w.version.user.root e result v j y)
      (name : e.key = f.name) (slot : e.value = some (descriptor staged sum))
      (apart : PageLineage.Unaffected v i.disk.arena.store staged (children f.format)) :
    UpdateRoot f x w s result.table (some (finish staged sum)) j y

-- The directory has its own checksum pass and root checksum. The
-- close returns the allocator's tracked set, in iteration order.
inductive Call (f : File) (x : State) (w : Draft Rows) (s : ServiceOps.State) :
    Root → Option Root → Work → MemoryOps.State → List Nat → Prop where
  | close {r slot i t j recorded set} (sum : BitVec 128)
      (live : x.active w) (closed : x.db.leak ≠ .openTable)
      (write : UpdateRoot f x w s r slot i t) (hash : ChecksumWrites.Run f i t j)
      (result : PageTracking.close t.user = some (set, .closed))
      (order : recorded.Perm set) :
    Call f x w s (finish r sum) slot j t recorded

structure Done (f : File) (x : State) (w : Draft Rows) (s : ServiceOps.State)
    (r : Root) (slot : Option Root) (j : Work) (t : MemoryOps.State) : Prop where
  actions : MemoryOps.Run (api f).config x.work s.alloc j t
  shape : Directory f j.disk.arena.store r
  same : match w.pending with
    | none => (api f).resolve x.store w.version.user.root = slot
    | some staged => ∃ u, slot = some u ∧ stamp staged = stamp u
  found : (api f).resolve j.disk.arena.store r = slot
  tree : Tree f j.disk.arena.store (slot.getD none) w.version.user.data

def Law :=
  ∀ f x w s r slot j t recorded, Valid (api f) x → NativeDispatch.Usable (api f) x s →
    Directory f x.store w.version.user.root → Call f x w s r slot j t recorded →
    Directory f j.disk.arena.store r ∧
    NativePrepare.Directory (api f) x w s r slot j t recorded

end MVCC.WriteDirectory
