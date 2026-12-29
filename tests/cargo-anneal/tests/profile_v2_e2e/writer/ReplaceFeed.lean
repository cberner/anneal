-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplaceStart

namespace Replace
open Spec Update TreeFlow TreeEdit PageLog
open WriterPage (page)
open Hit (c row key)
open Direct.Example.Pages (strict)

noncomputable def action :=
  Direct.Primitive.insert (Hit.supply.input c compareWords) Hit.pick Hit.dir
    Hit.db c 0 page 5 key value

-- The search sees a hit between two other entries. The transaction
-- already owns the page and the value fits exactly in the old slot.
theorem submit (post : Direct.Reads.Path × Rebuild.Grant → Prop)
    (ok : post (path, Hit.root)) : action post := by
  have sized : Grow.Input c key value := by
    refine ⟨?_, ?_, by decide, by decide⟩ <;> intro _ h <;> cases h <;> rfl
  have bytes : BuilderBudget.Pairs Hit.rows := by
    intro x mem
    change x ∈ [row 0 8, row 1 9, row 2 9] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  have strip : LeafEdit.gap c [row 0 8] [row 2 9] key := by
    constructor
    · intro _ mem
      cases List.eq_of_mem_singleton mem
      exact strict true (i := 0) (j := 1) (by decide) (by decide)
    · intro _ mem
      cases List.eq_of_mem_singleton mem
      exact strict true (i := 1) (j := 2) (by decide) (by decide)
  have edits : tip.x.CanEdit tip.a := by
    refine ⟨rfl, ?_⟩
    change LeafEdit.sufficientReplace c 1 value Hit.image
    exact ⟨(by change 52 - 8 + 8 < 4294967296; decide),
      (by change (0 : Int) ≤ Int.ofNat (64 - 52); decide)⟩
  refine ⟨(by change 1 ≤ 3; decide), ⟨sized, bytes, strip, fun _ => rfl⟩,
    Or.inr ⟨?_, Or.inl ⟨edits, ok⟩⟩⟩
  intro h
  have bad : true = false := h.1
  cases bad

end Replace
