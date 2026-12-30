-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteDirectory
import SharedView

namespace MVCC.DirectoryHeads
open Isolation PublicMap Reclaim
open OrderedTrees (Directory)
open GuardOps (State)

-- The generic driver permits an arbitrary directory interpreter.
-- For ordered byte reads, carry a decodable directory at every
-- root that might be used for an acquisition or a restore.
structure Head (f : File) (x : State) : Prop where
  current : Directory f x.store x.current.user.root
  held : ∀ v, x.holds v → Directory f x.store v.root
  draft : ∀ w, x.active w → Directory f x.store w.version.user.root

def Law :=
  ∀ f, (∀ pool, Head f (World.empty [] pool)) ∧
    ∀ x, Valid (api f) x → Head f x →
      Head f x.start ∧ Head f x.opened ∧
      (∀ op y, Reading (api f) x op y → Head f y) ∧
      (∀ y, Admin (api f) x y → Head f y) ∧
      ∀ s w, NativeDispatch.Usable (api f) x s → x.active w →
        (∀ c j t, StagedEdits.Call f x s w c j t → Head f (x.edit w c j)) ∧
        ∀ p system reset u ps j t, x.tracker.saves.Usable p →
          RollbackOps.Restore x.work s.alloc reset u →
          MemoryOps.Run (api f).config (undo x.work reset) { u with restored := ps } j t →
          Head f (x.restore w p system j)

end MVCC.DirectoryHeads
