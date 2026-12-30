-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimCutClient
import TrimPolicyProof
import TrimWithdrawProof

namespace MVCC.TrimCut
open TrimPolicy FileSpace Reclaim
open ServiceOps (State)

variable {d : Disk} {s : State} {l h : Layout} {k : Nat} {xs : Pool}

theorem Ready.input (ready : Ready d s l) : Input d s.alloc l := by
  refine ⟨ready.size, ready.live, ⟨ready.bits, ?_, ready.available.1⟩, ready.available⟩
  intro p region bit
  obtain ⟨cap, atR⟩ := ready.free p ((ready.bits p).mp bit)
  have width := (atR.resolve_left (Nat.not_lt_of_ge (Nat.le_of_eq region.symm))).2
  have order : p.order ≤ l.top := by
    apply Nat.le_of_not_gt
    intro above
    have start : 2 ^ p.order ≤ p.stop := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact Nat.not_le_of_lt ready.orders.2.2
      (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1) above) (Nat.le_trans start cap))
  exact ⟨ready.size.2.2.1, ready.size.2.2.2, ready.orders.1, ready.orders.2.1,
    ready.orders.2.2, order, (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr width⟩

theorem Ready.inside (ready : Ready d s l) {r i} (hit : unused s.alloc.free r i) :
    l.inside r i := by
  obtain ⟨p, mem, rfl, _, lt⟩ := hit
  obtain ⟨cap, last⟩ := ready.free p mem
  exact ⟨Nat.lt_of_lt_of_le lt cap, last.imp_right fun h => ⟨h.1, Nat.lt_of_lt_of_le lt h.2⟩⟩

theorem prefixOf (lt : strict l h) (r i) (hit : before h r i) : before l r i := by
  rcases lt with fewer | ⟨same, shorter⟩
  · exact .inl (hit.elim (fun e => Nat.lt_trans e fewer)
      (fun h => Nat.lt_of_le_of_lt (Nat.le_of_eq h.1) fewer))
  · rcases hit with early | ⟨eq, small⟩
    · exact .inl (Nat.lt_of_lt_of_eq early same)
    · exact .inr ⟨eq.trans same, Nat.lt_trans small shorter⟩

theorem retained (ready : Ready d s l) (cut : Result d s.alloc l k)
    {r i} (hit : unused s.alloc.free r i) :
    before (smaller l k) r i ↔ ¬TrimWithdraw.removed l.last (l.width - k) l.width r i := by
  obtain ⟨room, region⟩ := ready.inside hit
  have cap : (smaller l k).capacity = l.capacity := by
    unfold smaller
    split <;> rfl
  have inside : (smaller l k).inside r i ↔ before (smaller l k) r i :=
    ⟨And.right, fun h => ⟨cap.symm ▸ room, h⟩⟩
  rw [← inside, cut.prefixOf]
  constructor
  · rintro ⟨_, left | ⟨_, lt⟩⟩ ⟨eq, le, _⟩
    · exact Nat.ne_of_lt left eq.symm
    · exact Nat.not_le_of_lt lt le
  · intro preserved
    refine ⟨room, region.imp_right ?_⟩
    exact fun h => ⟨h.1, Nat.lt_of_not_ge fun ge => preserved ⟨h.1.symm, ge, h.2⟩⟩

theorem extent (ready : Ready d s l)
    {t : State} (rest : Remains s t (smaller l k)) :
    ∀ p, p ∈ t.alloc.free → (smaller l k).contains p := by
  intro p mem
  have pos := Pages.positive p
  have top := Nat.lt_of_le_of_lt (Nat.zero_le _) pos
  have endAt := Nat.sub_lt top (Nat.succ_pos 0)
  obtain ⟨inOld, retainedHere⟩ := (rest p.region (p.stop - 1)).mp
    ⟨p, mem, rfl, Nat.le_sub_one_of_lt pos, endAt⟩
  have last : ∀ i, p.stop - 1 < i → p.stop ≤ i :=
    fun _ lt => Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel top).symm) lt
  have cap : (smaller l k).capacity = l.capacity := by
    unfold smaller
    split <;> rfl
  exact ⟨cap.symm ▸ last _ (ready.inside inOld).1,
    retainedHere.imp_right fun h => ⟨h.1, last _ h.2⟩⟩

end MVCC.TrimCut
