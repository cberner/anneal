-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafFrames
import LastStart

namespace Last
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (engine c body pick supply)
open FirstInsert (key value image)
open PlanDelete Update.Descent

noncomputable def removed := Guard.reply gone saved
noncomputable def single := success (.fields [gone, absent, saved])

-- The three helpers return in reverse order. The innermost one
-- returns the shared guard directly and the leaf wraps it in Some.
noncomputable def outer := LeafFrames.outer removed
noncomputable def middle := LeafFrames.middle removed
noncomputable def inner : Blocks.Sample :=
  ⟨197, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 36, 37, 40, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 63, 67], some 67, some single⟩

noncomputable def row : Single := ⟨c, page, image true, 0, page⟩

noncomputable def slot : Frame.Code :=
  ⟨Direct.CutPath.erase false, Frame.singleStart saved false row true⟩

-- After selecting the last row the worker borrows its byte ranges,
-- releases the owned page and returns a handle to its old image.
private theorem snapshotPath (s : Single) (g : Data) :
    Blocks.Walk (Direct.CutPath.erase false)
      (some (success (.fields [gone, absent, g]))) (some 67)
      [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 63, 67] 47
      (pack [(1, helper s.c), (2, s.a.old), (3, .word s.i),
        (4, boolean false), (6, s.a.rd), (27, boolean true), (84, gone)])
      (Frame.events (Direct.CutPath.transfer false s true .delete) ++
        Frame.tailCalls g false s true) := by
  refine .call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (.call rfl ?_)))))
  refine .borrow rfl ⟨rfl, rfl, Frame.External.tracker⟩ ?_
  refine .call rfl (.skip rfl rfl rfl rfl ?_)
  exact .call rfl (.jump rfl (.jump rfl (.done rfl rfl rfl rfl rfl rfl)))

private theorem low : Blocks.Local slot inner := by
  apply Blocks.Walk.checked
  refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.yes rfl (by exact Nat.succ_pos _) (.call rfl (.call rfl (.call rfl ?_))))))))
  apply Blocks.Walk.trim [1, 2, 3, 4, 5, 6, 18, 27]
  refine .jump rfl (.jump rfl (.call rfl (.no rfl (by exact (show 0 ≠ 2 by decide))
    (.jump rfl (.jump rfl (.jump rfl ?_))))))
  apply Blocks.Walk.trim [1, 2, 3, 4, 6, 27, 84]
  exact snapshotPath row saved

noncomputable def descent := Subcall.cut saved (.tip job)

theorem intervals : Physical.Reads backend c history
    (Blocks.rules true c (key true) descent)
    [outer, middle, inner] [(1, 1), (1, 1), (0, 1)] := by
  refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · rintro p f ⟨rfl, rfl⟩
    exact ⟨low, [⟨page, .retire⟩], rfl, Nat.zero_le _, Nat.le_refl _, rfl⟩
  · rintro p f ⟨rfl, rfl⟩
    exact ⟨LeafFrames.mid row (key true) gone saved, [], rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩
  · rintro p f ⟨rfl, rfl⟩
    exact ⟨LeafFrames.high c page ((image true).drop 1) (key true) removed,
      [], rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩

-- The same final image would result if the parent retired the page
-- after the slot returned. The slot would then lack its publication.
example : ¬Physical.Reads backend c history
    (Blocks.rules true c (key true) descent)
    [outer, middle, inner] [(1, 1), (0, 1), (0, 0)] := by
  intro wrong
  obtain ⟨_, ops, paid, _, _, ok⟩ :=
    wrong.1.1.2 slot (Publish.cutAt job) ⟨rfl, rfl⟩
  have same : [Request.mk page .retire] = ops := Option.some.inj paid
  subst ops
  cases ok

end Last
