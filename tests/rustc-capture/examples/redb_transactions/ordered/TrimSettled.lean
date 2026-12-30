-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimRunClient
import TrimCutProof
import TrimTurnsProof

namespace MVCC.TrimRun
open TrimPolicy TrimCut TrimTurns FileSpace Reclaim
open ServiceOps (State)

variable {d : Disk} {s t y : State} {l m h : Layout} {force : Bool} {turn : Loop}

theorem finished (force s l) : shrunk (finish force s l) = false := by
  unfold finish
  split
  · rfl
  split <;> rfl

-- In maximum mode the only reason to retain a nonempty free
-- suffix is to keep the sole remaining page of the database.
theorem minimum (ready : TrimCut.Ready d s l) (none : reduction true s l = 0) :
    Settled s l := by
  obtain ⟨start, eq, _, _⟩ := (TrimPolicy.law _ _ _ ready.input).1
  have max : trailing s.alloc l ≤ l.width := eq.symm ▸ Nat.le_add_left _ _
  unfold TrimCut.reduction reduceBy at none
  split at none
  · rename_i empty
    exact .inl empty
  rename_i nonempty
  split at none
  · rename_i bad
    cases bad.2
  split at none
  · exact False.elim (nonempty none)
  rename_i notAll
  change min (l.width - 1) (trailing s.alloc l) = 0 at none
  have width : l.width = 1 := by
    apply Nat.le_antisymm _ ready.size.2.1
    rcases Nat.le_total (l.width - 1) (trailing s.alloc l) with le | ge
    · rw [Nat.min_eq_left le] at none
      exact Nat.le_of_sub_eq_zero none
    · rw [Nat.min_eq_right ge] at none
      exact False.elim (nonempty none)
  have full := Nat.le_antisymm max (width.symm ▸ Nat.pos_of_ne_zero nonempty)
  exact .inr ⟨Nat.eq_zero_of_not_pos (fun pos => notAll ⟨pos, full⟩), width⟩

theorem less (first : strict l m) (next : strict m h) : strict l h := by
  rcases first with a | ⟨a, b⟩ <;> rcases next with c | ⟨c, e⟩
  · exact .inl (Nat.lt_trans c a)
  · exact .inl (Nat.lt_of_le_of_lt (Nat.le_of_eq c) a)
  · exact .inl (Nat.lt_of_lt_of_eq c a)
  · exact .inr ⟨c.trans a, Nat.lt_trans e b⟩

theorem carry (first : Remains s t m) (next : Remains t y h)
    (earlier : ∀ r i, before h r i → before m r i) : Remains s y h := by
  intro r i
  rw [next, first]
  exact ⟨fun hit => ⟨hit.1.1, hit.2⟩,
    fun hit => ⟨⟨hit.1, earlier r i hit.2⟩, hit.2⟩⟩

theorem extendsBy {a xs} (trim : Shrink d s.alloc (s.resized a xs).alloc) :
    Extend d s (s.resized a xs) := by
  intro c g w x i ps eq enabled past
  subst d
  exact .trim past enabled trim

end MVCC.TrimRun
