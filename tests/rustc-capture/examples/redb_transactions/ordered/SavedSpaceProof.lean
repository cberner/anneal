-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SavedSpaceClient
import TrimBatchProof
import LayoutMathProof
import ExtendGridProof

namespace MVCC.SavedSpace
open FileSpace FileGrowth ExtendGrid BitmapOps BitmapPool Reclaim
open LayoutMath (index width)
open RollbackOps.SpaceProof (recorded)

variable {f : Format} {r i : Nat} {current saved : Layout}
  {d : Disk} {x : MemoryOps.State}

theorem fits (ready : Ready f current saved d x)
    {p : M1.Page} (free : used x.bitmap p = false) (same : p.region = index saved) :
    p.stop ≤ high f current saved := by
  obtain ⟨small, last⟩ := ready.limit p free
  unfold high
  split
  · rename_i count
    have eq : p.region = index current := by rw [same, index, index, count]
    rw [ExtendGrid.last, address, eq, ← LayoutMath.last ready.present.proper] at last
    exact Nat.le_of_add_le_add_left last
  · exact small

theorem header (ready : Ready f current saved d x) {mid}
    (drop : Discard (index saved) x.bitmap mid) :
    RegionLimits.Contains (region f current saved) (index saved) mid := by
  intro p same hit
  have free := ((drop p).mp hit).1
  have ok := LayoutMath.checked ready.present
  have cap := (ready.limit p free).1
  have nz := Nat.ne_of_gt ok.capacity
  have le : high f current saved ≤ f.capacity := by
    unfold high
    split
    · exact ok.extent.2
    · exact Nat.le_refl _
  have depth : f.capacity.log2 ≤ 20 :=
    Nat.le_of_lt_succ ((Nat.log2_lt (k := 21) nz).mpr
      (Nat.lt_of_le_of_lt ready.format.capacity (by decide)))
  have ord : 2 ^ p.order ≤ p.stop := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact ⟨le, ready.present.capacity, depth, Nat.log2_self_le nz, Nat.lt_log2_self,
    (Nat.le_log2 nz).mpr (Nat.le_trans ord cap),
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (fits ready free same)⟩

theorem position (valid : LayoutMath.Checked f saved) (limit : i < f.capacity) :
    address f r i < saved.slots f ↔ inside f saved r i := by
  rw [← LayoutMath.last valid.input.proper]
  constructor
  · intro h
    rcases Nat.lt_trichotomy r (index saved) with lt | eq | gt
    · exact .inl lt
    · subst r
      exact .inr ⟨rfl, Nat.lt_of_add_lt_add_left h⟩
    · exact False.elim (Nat.not_le_of_lt h (ordered gt valid.extent.2))
  · rintro (lt | ⟨eq, small⟩)
    · have hi : address f r i < address f r f.capacity := Nat.add_lt_add_left limit _
      exact Nat.lt_of_lt_of_le hi (ordered lt (Nat.le_refl _))
    · subst r
      exact Nat.add_lt_add_left small _

theorem holds (valid : LayoutMath.Checked f saved) {p : M1.Page}
    (held : last f p ≤ saved.slots f) :
    p.region < index saved ∨ p.region = index saved ∧ p.stop ≤ width f saved := by
  rw [← LayoutMath.last valid.input.proper] at held
  rcases Nat.lt_trichotomy p.region (index saved) with lt | eq | gt
  · exact .inl lt
  · rw [ExtendGrid.last, address, eq] at held
    exact .inr ⟨eq, Nat.le_of_add_le_add_left held⟩
  · have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (Pages.positive p)
    have positive : address f p.region 0 < last f p := Nat.add_lt_add_left pos _
    exact False.elim (Nat.not_le_of_lt
      (Nat.lt_of_le_of_lt (ordered gt valid.extent.2) positive) held)

theorem law : Law := by
  intro f current saved d x y ready
  constructor
  · constructor
    · rintro ⟨mid, drop, remove⟩
      obtain ⟨log, script⟩ := (TrimBatch.law.1 _ _ _ _ _ _ (header ready drop)).mp remove
      exact ⟨mid, log, drop, script⟩
    · rintro ⟨mid, log, drop, script⟩
      exact ⟨mid, drop, (TrimBatch.law.1 _ _ _ _ _ _ (header ready drop)).mpr ⟨log, script⟩⟩
  rintro ⟨mid, drop, remove⟩ contents
  have geometry := LayoutMath.checked ready.format
  have cut : Cut d x.bitmap y.bitmap (index saved) (width f saved) :=
    ⟨⟨mid, _, drop, fun _ => fits ready, remove⟩,
      fun n h => holds geometry (ready.live n h)⟩
  have pages : ∀ r i, unused y.free r i ↔ unused x.free r i ∧ inside f saved r i :=
    fun _ _ => RollbackOps.SpaceProof.retains cut ready.listed ready.available contents.1
  refine ⟨⟨contents, _, _, cut⟩, bounded ?_, pages, cut.live⟩
  intro r i present
  have kept := (pages r i).mp ((recorded contents.1).mpr present)
  have limit := (prefixFree ready.limit ((recorded ready.listed).mp kept.1)).1
  exact ⟨limit, (position geometry limit).mpr kept.2⟩

end MVCC.SavedSpace
