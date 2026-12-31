-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkActivateSpec
import ParkEnd
import FlushSeek
import UpdateBuild
import Init.RCases

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data unit)

theorem seek (a d b pending other pos failure) : Seek a d b pending other pos failure := by
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨k, page, ids⟩ := b
  cases d <;> cases k <;> cases pending <;> cases failure <;>
    exact .more 10 rfl (.done 17 rfl rfl)

theorem activate (a after d b other saved settled pos) : Activate a after d b other saved settled pos := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨rfl, .done 6 rfl rfl⟩
  · cases d <;> exact ⟨rfl, .more 9 rfl (.more 8 rfl (.done 11 rfl rfl))⟩
  · intro pending e
    cases d <;> cases pending <;>
      exact ⟨⟨rfl, .more 8 rfl (.done 10 rfl rfl)⟩, ⟨rfl, .more 9 rfl (.done 13 rfl rfl)⟩⟩

-- Re-expose both arguments before replacing the batch and on retry.
-- The frame is otherwise unchanged, including the live drop flags.
private theorem expose {s : Dispatch.Regs} (a b : Data) (ha : s 1 = some a) (hb : s 2 = some b) :
    ∀ i, s i = Dispatch.put (Dispatch.put s 1 (some a)) 2 (some b) i := by
  intro i
  unfold Dispatch.put
  split
  · subst i; exact hb
  split
  · subst i; exact ha
  rfl

theorem repair (a after final d b other saved settled pos) : Repair a after final d b other saved settled pos := by
  refine ⟨?_, ?_, ?_⟩
  · cases d <;> refine ⟨rfl, .more 9 rfl (.more 8 rfl ?_)⟩
    all_goals exact .same (expose _ _ rfl rfl) (.more 7 rfl (.more 7 rfl (.done 9 rfl rfl)))
  · intro e
    cases d <;> refine ⟨?_, ?_⟩
    all_goals refine ⟨rfl, .more 9 rfl (.more 8 rfl ?_)⟩
    all_goals refine .same (expose _ _ rfl rfl) (.more 7 rfl (.more 7 rfl ?_))
    all_goals first | exact .done 12 rfl rfl | exact .more 6 rfl (.done 14 rfl rfl)
  · intro next
    cases d <;> refine ⟨rfl, .more 9 rfl (.more 8 rfl ?_)⟩
    all_goals refine .same (expose _ _ rfl rfl) (.more 7 rfl (.more 7 rfl ?_))
    all_goals exact .same (expose _ _ rfl rfl) (.more 7 rfl (.done 14 rfl rfl))

theorem resume {w : Scan.World} {h t} (ord : KeyOrder w.cfg w.cmp)
    (route : Scan.Routing w.cfg w.cmp w.search) (base : Update.Valid w.cfg w.store h t)
    (small : (Update.rows t).length < 2 ^ 64) (pool sum b d fault)
    (legal : Scan.LegalGap w.cfg (gap b.bound d)) : Resume w pool h t sum b d fault := by
  cases t with
  | none => exact ⟨[], absent, none, ⟨rfl, .more 11 rfl (.done 14 rfl rfl)⟩,
      fun _ _ => seek .., rfl, rfl, rfl⟩
  | some tree =>
    rw [Update.singleton] at small
    obtain ⟨z, good⟩ := Flush.refocus ord route base small (gap b.bound d) legal pool sum fault
    have copy := good
    obtain ⟨_, _, x, _, _, _, _, _, _, _, reached⟩ := copy
    cases reached with
    | refused _ _ ret | interrupted _ _ _ _ ret =>
      exact ⟨_, absent, some _, ret, fun _ _ => seek .., _, good, rfl⟩
    | positioned _ _ _ _ ret =>
      exact ⟨_, _, none, ret, fun _ _ => seek .., _, good, rfl⟩

end TableProgress.Park
