-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafFrames
import TraceHit

namespace Hit.Deferred
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open PlanDelete Update.Descent

noncomputable def outer := LeafFrames.outer removed
noncomputable def middle := LeafFrames.middle removed

-- The slot helper has permission to erase in place. It borrows
-- the selected range, releases the shared handle and returns a
-- deferred erase. Neither the slot nor a parent has retired a page.
noncomputable def inner : Blocks.Sample :=
  ⟨197, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23,
    24, 25, 26, 27, 28, 30, 68, 33, 34, 35, 64, 65, 66, 67],
    some 67, some single⟩

noncomputable def selected : Single := ⟨c, page, image, 1, page⟩
noncomputable def slot : Frame.Code :=
  ⟨Direct.CutPath.erase false, Frame.singleStart saved false selected true⟩

private theorem borrow (s : Single) (g : Data) (pos : s.start ≤ s.stop) :
    Blocks.Walk (Direct.CutPath.erase false)
      (some (success (.fields [subtree s.p, absent, g]))) (some 67)
      [24, 25, 26, 27, 28, 30, 68, 33, 34, 35, 64, 65, 66, 67] 24
      (pack [(1, helper s.c), (2, s.a.old), (3, .word s.i),
        (39, .word s.start), (40, .word s.stop), (45, absent)])
      (Frame.events [Direct.CutPath.number false s, Direct.Path.release s.p s.page,
        .call 171 [allocator s.c, num s.p] (success (writable s.p)),
        .call (Direct.Path.fixed false) [] (width s.c.keyWidth),
        .call 21 [writable s.p, .word s.start, .word (s.stop - s.start),
          .word s.i, width s.c.keyWidth] g]) := by
  refine .call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl (
    .jump rfl (.check rfl (Nat.not_lt_of_ge pos) ?_))))))
  exact .call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.done rfl rfl rfl rfl rfl rfl))))))

private theorem low : Blocks.Local slot inner := by
  apply Blocks.Walk.checked
  refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.yes rfl (by exact Nat.succ_lt_succ (Nat.succ_pos _))
      (.call rfl (.call rfl (.call rfl ?_))))))))
  apply Blocks.Walk.trim [1, 2, 3, 4, 5, 6, 18, 27]
  refine .jump rfl (.jump rfl (.call rfl (.yes rfl rfl
    (.call rfl (.jump rfl (.jump rfl (.jump rfl ?_)))))))
  apply Blocks.Walk.trim [1, 2, 3, 39, 40, 45]
  exact borrow selected saved (by change 36 ≤ 44; decide)

noncomputable def descent := Subcall.cut saved (.tip job)

theorem intervals : Physical.Reads backend c (history held)
    (Blocks.rules true c key descent)
    [outer, middle, inner] [(0, 0), (0, 0), (0, 0)] := by
  refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · rintro p f ⟨rfl, rfl⟩
    exact ⟨low, [], rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩
  · rintro p f ⟨rfl, rfl⟩
    exact ⟨LeafFrames.mid selected key (subtree page) saved, [],
      rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩
  · rintro p f ⟨rfl, rfl⟩
    exact ⟨LeafFrames.high c page (image.drop 1) key removed,
      [], rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩

end Hit.Deferred
