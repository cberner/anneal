-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FiniteTable
import PageLineage
import PageScope

namespace MVCC.TableEvents
open Isolation Reclaim PublicMap TableBytes
open PageEvents (backend Consistent readAt)
open TableCaller (finish entries Completion)

def start (e : TableCaller.Edit) :=
  (backend e.base).read e.before.version

-- The suffix consists of exactly the deliveries appended by this
-- invocation and any release. A subsequent call may reuse the prefix
-- or open a fresh view of the same cache, scoped to its own tree.
structure Call (f : File) (h : Work) (x : MemoryOps.State) (r : Root)
    (e : TableCaller.Edit) (result : Completion) (v : PageEvents.Version)
    (j : Work) (y : MemoryOps.State) : Prop where
  legal : FiniteTable.Admitted f h.disk.arena.store r e
  scope : start e = PageScope.cache h.disk.arena.store e.before.tree
  returned : finish f e = some result
  suffix : result.after = e.before.version ++ v
  memory : PageEvents.Run f (start e) h x v j y

def Lineage (f : File) (h : Work) (r : Root) (j : Work) (root : Root) :=
  ∀ p, Reach (TreeStorage.children f.format) j.disk.arena.store (seed root) p →
    p ∈ j.ledger.members ∨
    (Reach (TreeStorage.children f.format) h.disk.arena.store (seed r) p ∧
      j.disk.arena.store p = h.disk.arena.store p)

structure Installed (f : File) (h : Work) (x : MemoryOps.State) (r : Root)
    (e : TableCaller.Edit) (result : Completion) (v : PageEvents.Version)
    (j : Work) (y : MemoryOps.State) : Prop where
  caller : TableCaller.Observed f e result
  actions : MemoryOps.Run (api f).config h x j y
  edit : Changed f h.disk.arena.store r (Update.rows e.before.tree) e.key e.value
    result.old j.disk.arena.store result.table (entries e)
  output : ∃ level tree, TreeStorage.Holds f.format j.disk.arena.store result.table
    level tree ∧ DirectoryMap.rows tree = entries e ∧
    ∀ t, tree = some t → ∀ p, p ∈ t.pages → PageLineage.Origin (start e) v j p
  lineage : Lineage f h r j result.table
  directory : e.key = f.name →
    (api f).resolve h.disk.arena.store r = result.old.bind (fun b => read (encode b)) ∧
    (api f).resolve j.disk.arena.store result.table =
      e.value.bind (fun b => read (encode b))

def Law :=
  ∀ f now id h x r e result v j y,
    Sound (api f).config now id h → MemoryOps.Aligned (api f).config h x →
    Call f h x r e result v j y → Installed f h x r e result v j y

end MVCC.TableEvents
