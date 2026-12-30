-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderEvents
import TableEvents
import MoveTable
import PhysicalDriver

namespace MVCC.StagedEdits
open Reclaim Isolation PublicMap QueryCalls
open GuardOps (State)
open TableCaller (entries)
open PageLineage (Unaffected)

noncomputable def current (f : File) (x : State) (w : Draft Rows) :=
  (api f).effective x.store w.version.user.root w.pending

def Inspect (f : File) (x : State) (w : Draft Rows) (q : Query) (a : Answer) :=
  Opened f x.store w.version.user.root ∧ Returned f x.store (current f x w) q a

-- Before the directory is flushed, the table is reached through its
-- pending root. The directory pages themselves are outside the scope
-- of a table edit. Its old descriptor may already be stale.
inductive Call (f : File) (x : State) (s : ServiceOps.State) (w : Draft Rows) :
    Change Rows → Work → MemoryOps.State → Prop where
  | edit {e result v j y} (opened : Opened f x.store w.version.user.root)
      (step : TableEvents.Call f x.work s.alloc (current f x w) e result v j y)
      (apart : Unaffected v x.store w.version.user.root (TreeStorage.children f.format)) :
    Call f x s w
      (change (.update e.key e.value result.old) w.version.user.root (entries e)
        w.version.system j (some result.table)) j y
  | create {e result v j y} (closed : w.pending = none)
      (step : TableEvents.Call f x.work s.alloc w.version.user.root e result v j y)
      (named : e.key = f.name) (missing : result.old = none)
      (descriptor : e.value = some (TableBytes.decode TableBytes.empty)) :
    Call f x s w (change (.bulk []) result.table [] w.version.system j none) j y
  | move {a ret recv m j y} (opened : Opened f x.store w.version.user.root)
      (same : current f x w = MoveTable.before a)
      (legal : MoveTable.Legal f x.work s.alloc a)
      (run : MoveTable.Call f x.work s.alloc a ret recv m)
      (service : MoveStore.Service f x.work s.alloc
        (Reach (TreeStorage.children f.format) x.store (seed w.version.user.root)) m j y) :
    Call f x s w
      (change .relocate w.version.user.root w.version.user.data w.version.system
        j (some (MoveTable.after a))) j y

def Law :=
  ∀ f x s w, Valid (api f) x → NativeDispatch.Usable (api f) x s → x.active w →
    (∀ q a, Inspect f x w q a →
      a = (api f).expected w.version.user.data q ∧ (api f).inspect x.store w q a) ∧
    ∀ c j t, Call f x s w c j t →
      MemoryOps.Run (api f).config x.work s.alloc j t ∧
      PhysicalDriver.ChangeOf (api f) x w j c

end MVCC.StagedEdits
