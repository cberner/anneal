-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditInput

namespace SplitEdit
open Spec Dispatch TreeFlow TreeEdit PageLog Update
open Direct.Example.Pages (strict)
open Hit (c row)
open WriterPage (page)

theorem starts : Starts c dir store 0 tree := by
  apply Hit.onLeaf
  refine ⟨(fun h => by cases h), (by change 3 < 65536; decide), ?_, ?_, ?_, 0,
    Tree.Sample.valid _ (by decide), (by change 0 < 64; decide),
    List.replicate 12 0, rfl, rfl, ?_⟩
  · refine .cons ?_ (.cons ?_ (.cons (fun _ h => by cases h) .nil))
    · intro item mem
      cases mem with
      | head => exact strict true (i := 0) (j := 1) (by decide) (by decide)
      | tail _ m =>
        cases List.eq_of_mem_singleton m
        exact strict true (i := 0) (j := 3) (by decide) (by decide)
    · intro item mem
      cases List.eq_of_mem_singleton mem
      exact strict true (i := 1) (j := 3) (by decide) (by decide)
  · intro x mem
    change x ∈ [little 8 0, little 8 1, little 8 3] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  · intro x mem
    change x ∈ [little 8 8, little 8 9, little 8 11] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  · exact (show 64 < 18446744073709551616 by decide)

noncomputable def tip : Cascade.Tip :=
  ⟨⟨c, page, image, 5, 0, key, value⟩, true, true, false,
    LeafCall.miss, [row 0 8, row 1 9], [row 3 11]⟩

theorem gap : LeafEdit.gap c tip.l tip.r key := by
  constructor
  · intro x mem
    cases mem with
    | head => exact strict true (i := 0) (j := 2) (by decide) (by decide)
    | tail _ m =>
      cases List.eq_of_mem_singleton m
      exact strict true (i := 1) (j := 2) (by decide) (by decide)
  · intro x mem
    cases List.eq_of_mem_singleton mem
    exact strict true (i := 2) (j := 3) (by decide) (by decide)

theorem needsBoth : Rebuild.divide c tip.rows ∧
    ¬tip.x.CanEdit tip.a ∧ ¬tip.x.Append tip.a := by
  refine ⟨⟨(show 1 < 4 by decide), .inl (show 64 < 68 by decide)⟩, ?_, ?_⟩
  · intro h
    have bad : 16 ≤ 12 := h.2.2.2.2
    exact (by decide : ¬16 ≤ 12) bad
  · intro h
    have bad : 2 = 3 := h.2.1
    cases bad

end SplitEdit
