-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditTree

namespace SplitEdit
open Spec Dispatch TreeFlow TreeEdit PageLog Update
open Direct.Example.Pages (strict)
open Hit (c row pick)
open WriterPage (page)

private theorem keep {p q : Page} {d next}
    (ok : separate p q) (fresh : Fresh d p) : Fresh (PageLog.put d q next) p := by
  intro x node h
  unfold PageLog.put at h
  split at h
  · rename_i eq
    cases x
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact ok
  · exact fresh _ _ h

private theorem fresh {i : Nat} : Fresh dir (grant i).p := by
  refine keep (Or.inr (Or.inr ?_)) (fun _ _ h => by cases h)
  change 2 ≤ (2 + i) * 1
  rw [Nat.mul_one]
  exact Nat.le_add_right _ _

def sep := little 8 1
noncomputable def path := Direct.Reads.Path.leaf tip (.split (grant 0) (grant 1) sep)
noncomputable def action :=
  Direct.Primitive.insert (feed.input c compareWords) pick dir store c 0 page 5 key value

-- Allocate the two leaves before retiring the input. Build a distinct
-- branch after both leaves have been recorded in the directory.
theorem submit (post : Direct.Reads.Path × Rebuild.Grant → Prop)
    (ok : post (path, grant 2)) : action post := by
  have sized : Grow.Input c key value := by
    refine ⟨?_, ?_, by decide, by decide⟩ <;> intro _ h <;> cases h <;> rfl
  have bytes : BuilderBudget.Pairs old := by
    intro x mem
    change x ∈ [row 0 8, row 1 9, row 3 11] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  refine ⟨(by change 2 ≤ 3; decide), ⟨sized, bytes, gap, ?_⟩, Or.inr ⟨?_,
    Or.inr ⟨needsBoth.2.1, Or.inr ⟨?_, Or.inr ⟨fun h => needsBoth.2.2 h.2,
    Or.inl ⟨needsBoth.1, ?_, ?_, ?_, ok⟩⟩⟩⟩⟩⟩
  · intro h
    cases h
  · intro h
    have bad : 3 = 1 := h.2.1
    cases bad
  · intro h
    have bad : false = true := h.1
    cases bad
  · constructor
    · exact ⟨⟨fresh (i := 0), ⟨⟨by decide, by decide, by decide⟩, by decide,
        rfl, by decide, by decide⟩⟩, fun _ h => (by cases (by decide : ¬64 < 36) h)⟩
    · refine ⟨⟨keep ?_ (fresh (i := 1)), ⟨⟨by decide, by decide, by decide⟩, by decide,
        rfl, by decide, by decide⟩⟩, fun _ h => (by cases (by decide : ¬64 < 36) h)⟩
      exact Or.inr (Or.inr (show 3 ≤ 3 by decide))
  · change Grow.Key c sep
    exact ⟨fun _ h => by cases h; rfl, by decide⟩
  · refine ⟨keep ?_ (keep ?_ (keep ?_ (fresh (i := 2)))),
      ⟨⟨by decide, by decide, by decide⟩, by decide, rfl, by decide, by decide⟩⟩
    · exact Or.inr (Or.inr (show 2 ≤ 4 by decide))
    · exact Or.inr (Or.inr (show 4 ≤ 4 by decide))
    · exact Or.inr (Or.inr (show 3 ≤ 4 by decide))

end SplitEdit
