-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterSpillValues
import LeafState

namespace WriterSpill
open Trusted.MirAst Trusted.MirSemantics WriterHeap WriterRoots
open LeafContext (Data)
open LeafState (Running Saved lastId)
open Spec (Bytes Entry)

variable {d : Data} {e : Option Entry} {page : Bytes} {locals : List Allocation}
  {s : StateTb} {x y : Heap} {lay : LayoutData} {bytes : List AllocByte}

private theorem last_ge_two (e : Option Entry) : 2 ≤ lastId e := by
  cases e <;> simp only [lastId] <;> decide

/-- Only the builder's embedded page pointer has a stored tag. -/
theorem clean (h : Running d e page s x locals) :
    ∀ u, u ∈ s.memTags → u.allocId ≠ s.mem.nextAllocId := by
  rw [h.tags]
  intro u mem
  rw [List.mem_singleton.mp mem]
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (last_ge_two e) h.next)

/-- Extend the list of stack temporaries without changing any prior
allocation or any of the protected receiver and argument tags. -/
theorem running (h : Running d e page s x locals)
    (ok : Valid (memory s.mem lay bytes) y)
    (branch : Fork (spill x s.mem.nextAllocId lay.size) y
      s.mem.nextAllocId .shared none) :
    Running d e page (state s x.next lay bytes) y
      (locals ++ [allocation s.mem.nextAllocId lay bytes]) := by
  have prior (j : Nat) (le : j ≤ lastId e) : y.path j = x.path j :=
    path_away branch (Nat.ne_of_gt (Nat.lt_of_le_of_lt le h.next))
  have saved : Saved e y := by
    have frames : y.tree.frames = x.tree.frames := branch.stack
    refine ⟨frames.trans h.frames, ?_, ?_, ?_, ?_⟩
    · rw [prior 2 (last_ge_two e)]
      exact h.builder
    · rw [prior 1 (Nat.le_trans (by decide) (last_ge_two e))]
      exact h.pageRoot
    · intro a eq
      rw [prior 3 (by rw [eq, lastId] <;> decide)]
      exact h.key a eq
    · intro a eq
      rw [prior 4 (by rw [eq, lastId] <;> decide)]
      exact h.value a eq
  refine ⟨⟨h.caller, ?_⟩, saved, h.stored, h.length, h.tags,
    Nat.lt_succ_of_lt h.next, ?_, ?_, ok⟩
  · let ⟨dead, old, allocs⟩ := h.allocs
    refine ⟨dead, old, ?_⟩
    dsimp only [state, memory]
    rw [allocs, List.append_assoc, List.append_assoc]
  · intro j gt
    exact (lookup_away (m := s.mem) (Nat.ne_of_lt gt) lay bytes).trans
      (h.free j (Nat.le_of_lt gt))
  · intro j gt
    exact fresh_away branch (h.fresh _ (Nat.le_refl _))
      (Nat.ne_of_lt gt) (h.fresh j (Nat.le_of_lt gt))

end WriterSpill
