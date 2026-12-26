-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CursorLoop
import LeafEraseProofs

namespace TreeFlow.Driver
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow Repair

variable {c : Config} {hs xs : List Hop} {i n : Nat} {ids : List Nat}

theorem skip (a : Cut) (hs : List Hop) (old : Data) (allow : Bool)
    (none : a.ids = []) : Skip a hs old allow := by
  have zero : (a.ids.map Data.word).length = 0 := by rw [none]; rfl
  exact .jump rfl (.yes rfl zero (.jump rfl (.done rfl rfl)))

theorem bulk (a : Cut) (valid : lengthBound hs) (p : Page)
    (sum : Nat) (ne : a.ids ≠ []) (size : a.ids.length ≤ n)
    (allow own : Bool) : Bulk a hs p sum n allow own := by
  have nonzero : (a.ids.map Data.word).length ≠ 0 := by
    rw [List.length_map]
    exact Nat.ne_of_gt (List.length_pos_iff.mpr ne)
  refine .jump rfl (.no rfl nonzero (.jump rfl (.call rfl (.jump rfl (.jump rfl
    (.jump rfl (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 3, 4, 11, 14, 31] ?_))))))))))
  exact unwind (c := a.c) (ids := a.ids) false valid.1 valid.2 size
    (Nat.zero_add _) (cutResult _ _ _ _ _)

theorem pop (a : Single) (valid : lengthBound hs) (p : Page)
    (sum : Nat) (pos : 0 < n) (own : Bool) : Pop a hs p sum n own := by
  refine .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl
    (.jump rfl (.jump rfl (.trim [1, 3, 5, 8, 9, 10, 27] ?_))))))))
  exact unwind (c := a.c) (ids := []) true valid.1 valid.2 pos
    (Nat.zero_add _) (cutResult _ _ _ _ _)

theorem cursor (cut : Cut.Law) : CursorLaw := by
  intro hs ok
  refine ⟨positions hs, fun a old allow => skip a hs old allow, ?_⟩
  intro a d s xs p sum n support free base atP saved ne legal size
  let ⟨exec, single, _⟩ := cut a d s xs support free base atP saved ne legal
  have count := (rows legal a.c).count
  rw [plan_length] at count
  have bound := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq count)
  have limit := Nat.le_trans bound size
  refine ⟨exec, limit, bulk a ok p sum ne limit, ?_⟩
  intro i one
  rw [one] at limit
  exact ⟨single i one, limit, pop _ ok p sum limit⟩

end TreeFlow.Driver
