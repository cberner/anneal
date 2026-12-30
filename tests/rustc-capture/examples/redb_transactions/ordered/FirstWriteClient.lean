-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstWrite
import StagedEdits

namespace MVCC.FirstWrite.Client
open PublicMap Reclaim TableBytes Isolation

noncomputable def result (a : Seed) (f : File) : TableCaller.Completion :=
  ⟨none, some (header a.page 999 1), (a.input f).delivered⟩

variable {f : File} {a : Seed} {now id : Nat} {h j : Work} {x y : MemoryOps.State}

theorem placed (law : Law) (checked : Checked a f) (ok : Sound (api f).config now id h)
    (aligned : MemoryOps.Aligned (api f).config h x) (sent : Delivered a f h x j y) :
    ∃ q n out, let e := (a.input f).edit q n out
      FiniteTable.Returned (a.input f) n out ∧
      TableEvents.Call f h x none e (result a f) (a.input f).delivered j y ∧
      TableEvents.Installed f h x none e (result a f) (a.input f).delivered j y := by
  obtain ⟨q, n, out, ⟨old, table, after⟩, ran, miss, root, call, installed⟩ :=
    (law a f checked).2 _ _ _ _ _ _ ok aligned sent
  have tail : after = (a.input f).delivered := call.suffix
  change old = none at miss
  change table = _ at root
  subst old
  subst table
  subst after
  exact ⟨q, n, out, ran, call, installed⟩

-- A new directory carries an empty descriptor. Its root is live even
-- though the table itself still has no pages.
theorem create (law : Law) (checked : Checked a f) (name : a.key = f.name)
    (value : a.value = decode TableBytes.empty)
    {u : GuardOps.State} {s : ServiceOps.State} {w : Draft Rows}
    (ok : Sound (api f).config now id u.work)
    (aligned : MemoryOps.Aligned (api f).config u.work s.alloc)
    (sent : Delivered a f u.work s.alloc j y) (closed : w.pending = none)
    (absent : w.version.user.root = none) :
    StagedEdits.Call f u s w
      (change (.bulk []) (some (header a.page 999 1)) [] w.version.system j none) j y := by
  obtain ⟨_, _, _, _, call, _⟩ := placed law checked ok aligned sent
  rw [← absent] at call
  exact .create closed call name rfl (congrArg some value)

end MVCC.FirstWrite.Client
