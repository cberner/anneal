-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicDriver

namespace MVCC.DraftPages
open PublicMap Reclaim Isolation
open GuardOps (State)
open StagedEdits (current)

-- The writer may keep a table outside its directory until close. In
-- that case its old descriptor need no longer lead to live pages.
def On (f : File) (h : Work) (r : Root) :=
  Reach (TreeStorage.children f.format) h.disk.arena.store (seed r)

def From (f : File) (source : Root) (h : Work) (r : Root) :=
  ∀ p, On f h r p → p ∈ h.ledger.members ∨
    Reach (api f).config.links h.disk.arena.store (seed source) p

def Paths (f : File) (source : Root) (h : Work) (dir table : Root) :=
  From f source h dir ∧ From f source h table

def Tracked (f : File) (x : State) :=
  ∀ w, x.active w → Paths f x.source.root x.work w.version.user.root (current f x w)

def Saved (f : File) (x : State) (r : Root) (binding : Option Root) (j : Work) :=
  Paths f x.source.root j r (binding.getD none)

-- No ownership or source membership is required from the editor.
-- The extent checks are per primitive call. Derive the ancestry of
-- both trees on the entire public prefix, including restore.
def Law := ∀ f,
  (∀ pool bits xs x s c, Start f pool bits →
    PublicDriver.Run f (World.empty [] pool) (PhysicalDriver.initial bits pool)
      xs x s RangeLog.blank c →
    Tracked f x) ∧
  ∀ x s, PublicDriver.Ready f x s → Tracked f x →
    (∀ op y t, PublicDriver.Invoke f x s op y t → Tracked f y) ∧
    ∀ w r binding j t recorded, WriteDirectory.Call f x w s r binding j t recorded →
      Saved f x r binding j

end MVCC.DraftPages
