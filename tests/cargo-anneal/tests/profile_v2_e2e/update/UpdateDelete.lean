-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateSelection
import GuardDelete
import UpdateResult
import EntryCommit

namespace Update
open Spec Dispatch TreeFlow TreeEdit PageLog

variable {c : Config} {cmp : Compare} {pick : Spec.Separator} {b : Direct.Instance}
  {fixed : Bool}

private theorem after {s db d h v k ys root}
    (fixed : Bool) (ord : KeyOrder c cmp) (base : Starts c d s h v)
    (effect : Direct.Dropped k v.rows ys) (size : ys.length + 1 = v.rows.length)
    {e} (finalTree : After c e db h ys root) :
    Output fixed c cmp s h (some v) k none (lookup k v.rows) db root
      (v.rows.length - 1) := by
  have out := dropped ord (orderedBefore ord base) effect
  have len : ys.length = v.rows.length - 1 := by
    rw [← size, Nat.add_sub_cancel]
  have fits : v.rows.length - 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans base.short (by decide))
  have old : lookup k (rows (some v)) = lookup k v.rows := by rw [singleton]
  cases root with
  | none =>
    obtain ⟨_, rfl⟩ := finalTree
    refine output (t := some v) (h := h) (root := none) (level := 0)
      (db := db) fixed ord base.2.1 rfl rfl len fits old ?_
    rw [singleton]
    exact out
  | some x =>
    obtain ⟨level, _, t, newRoot, newRows, valid, _⟩ := finalTree
    refine output (t := some v) (h := h) (root := some t) (level := level)
      fixed ord base.2.1 valid (congrArg some newRoot) ?_ fits old ?_
    · rw [singleton, newRows, len]
    · rw [singleton, singleton, newRows, out]

theorem deletes (types : fixed = true → Point.Types fixed c) (ord : KeyOrder c cmp)
    (pages : PageLog.Law) (repair : TreeFlow.Repair.Law)
    (direct : Direct.DeleteKey b c pick) : DeleteLaw fixed c cmp pick b := by
  refine ⟨?_, ?_, ?_⟩
  · intro k key
    refine ⟨enterRemove _ _ _, direct.1 k true, remove key c 0 [] absent,
      Public.remove key (direct.1 k true), ?_⟩
    intro s
    exact output (t := none) (h := 0) (s := s) (root := none)
      (level := 0) (db := s) fixed ord rfl rfl rfl rfl (by decide) rfl rfl
  · intro d s h v t k sum base key root seen look n before
    obtain ⟨_, calls, miss, _⟩ :=
      direct.2.1 d s h v t k true sum.toNat base root seen
    obtain ⟨hit, path⟩ :=
      deletePath fixed ord base.1.2.2 base.image root seen calls.1 look
    have noneFound : lookup k v.rows = none := by
      cases eq : lookup k v.rows with
      | none => rfl
      | some => rw [eq] at hit; cases hit
    rw [noneFound] at path
    have walk := (Direct.Path.descend (!fixed) t seen calls.1).1
    refine ⟨enterRemove _ _ _, ⟨calls.1, walk, calls.2.2⟩, path, miss, remove key c 1 [_] absent,
      Public.remove key miss,
      output (t := some v) (h := h) (root := some v) (level := h)
        fixed ord base.2.1 base.2.1 (congrArg some root.symm) ?_
        (Nat.lt_trans base.short (by decide)) ?_ ?_⟩
    · rw [singleton]
    · rw [singleton, noneFound]
    · rw [singleton, noWrite ord noneFound]
  · intro j d s h v t hs r rs ids sum root ts k base key config top one allow
      look erase install before writes n start old
    have slot := selected ord base.1.2.2 one erase look
    obtain ⟨_, checked, calls, _, _, rem, _, run, pending, backed⟩ :=
      direct.2.2 j d s h v t hs r rs ids sum.toNat root ts k base config top
        (small base) one slot erase install
    rw [allow] at calls rem
    have seen := (checked.2.2.2.2.2.2.2.2 one).1
    obtain ⟨hit, path⟩ :=
      deletePath fixed ord base.1.2.2 base.image top seen calls.1 look
    rw [releasedAt erase] at path
    have same : Driver.found true = saved (lookup k v.rows) := by
      cases eq : lookup k v.rows with
      | none => rw [eq] at hit; cases hit
      | some => rfl
    have walk := (Direct.Path.descend (!fixed) t seen calls.1).1
    have input : RemovePath.Inputs j.a.c d s := config.symm ▸ base.1
    have repaired := (Direct.Repair.ascend (!fixed) pages repair input checked.2.1).2
    have sound := checked.1.2.2
    have count : j.n = 1 := by
      obtain ⟨_, _, ids, _⟩ := slot
      rw [RemovePath.Job.n, ids]
      rfl
    rw [config, count] at sound
    refine ⟨enterRemove _ _ _, checked, ⟨calls.1, walk, calls.2.2⟩,
      Direct.CutPath.foundFor _ base.1.2.2 true t seen, repaired, path, rem,
      Direct.Publish.writeFor _ base top sound install, same,
      remove key c 1 [_] _, run, pending, ?_⟩
    obtain ⟨all, protect, db, ran, present, free, frame, settled, ys,
      changed, dropped, size, result⟩ := backed
    exact ⟨all, protect, db, ran, present, free, frame, settled,
      Guard.published (Guard.opened erase).saved pending run all ran,
      Guard.deleted types ord base key config top one allow look erase install seen
        calls sum.toNat changed size, after fixed ord base dropped size result⟩

end Update
