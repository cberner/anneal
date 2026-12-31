-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutCommit
import MutErase
import MutObserve

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

theorem select {a i allow d pos l r t x log}
    (view : i.view = some t)
    (path : Scan.AtGap a.cfg i.db i.height t x l r) (has : d.has x)
    (visit : Visit a i allow d pos (position x) (ok (flag true)) log) :
    ∃ e u v, Selected a i allow d pos l r t x e u v log := by
  obtain ⟨e, _, _, take, row, _⟩ := consume (a := a) (i := i) path has
  cases take
  · exact ⟨e, _, _, view, visit, path, has, .next, row⟩
  · exact ⟨e, _, _, view, visit, path, has, .prev, row⟩

theorem removing : Removing := by
  intro a i valid pos l r path d allow why
  have skip := applied (no_run i.root pos true)
  have ready := settled (clean i.root pos)
  rcases prepare valid path allow d why with stop | found | failed
  · obtain ⟨spent, log, checked⟩ := stop
    have result := erase_empty checked ready
    exact .inl ⟨spent, log, checked, ((changeGap true d _ _ _).1 _ log skip).1 _ result⟩
  · obtain ⟨t, x, log, view, here, has, visit⟩ := found
    obtain ⟨e, u, v, pick⟩ := select view here has visit
    refine .inr (.inl ⟨t, x, e, u, v, log, pick, ?_, ?_⟩)
    · intro p grant
      obtain ⟨j, applied, pair, erased⟩ := pick.commit valid grant
      have ran := pick.erase ready j.root (p.key (d.slot x) e) (p.value (d.slot x))
      exact ⟨j, applied, pair, erased, ((changeGap true d _ _ _).1 _ _ skip).1 _ ran⟩
    · intro e root
      exact ((changeGap true d _ _ _).1 _ _ skip).2 e (pick.fail ready root e)
  · obtain ⟨next, log, visit⟩ := failed
    exact .inr (.inr ⟨next, log, visit,
      ((changeGap true d _ _ _).1 _ log skip).2 why (erase_failed visit ready)⟩)

end MutCursor
