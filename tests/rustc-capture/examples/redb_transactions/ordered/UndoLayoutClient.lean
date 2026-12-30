-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoLayout

namespace MVCC.UndoLayout.Client

-- Removing the second region drops both its two data pages and
-- its header. A byte size that counts only the data is refused.
def grown : File := ⟨⟨64, 2, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩

theorem valid : Valid grown :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, ⟨by decide, by decide⟩,
    by decide, by decide⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, ⟨by decide, by decide⟩,
    by decide, by decide⟩, by decide⟩

theorem resize (law : Law) (failed : Bool) :
    (∃ t : Option Sample, Entered grown ⟨false, 448, 256, failed⟩ t) ∧
    ∀ M (t : Option (Calls M)), ¬Entered grown ⟨false, 448, 320, failed⟩ t := by
  refine ⟨(law _ valid).1 false failed, ?_⟩
  intro M t hit
  have recorded := ((law _ valid).2 _ _ _ hit).1
  cases t with
  | none => cases recorded.1
  | some s =>
    have bad : 320 = 256 := recorded.2.2.1
    cases bad

theorem unchanged (law : Law) (a : File) (ok : Valid a) (same : a.saved = a.current)
    {M} {q} {t : Option (Calls M)} (start : Entered a q t) : q.change = none := by
  rw [((law _ ok).2 _ _ _ start).2]
  simp [File.resize, File.grew, same]

end MVCC.UndoLayout.Client
