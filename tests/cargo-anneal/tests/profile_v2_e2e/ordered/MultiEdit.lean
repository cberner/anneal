-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiEditSpec

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

theorem insertWrap (n m k v out) : wrapped .groupInsert .groupInsertInner n m k v out :=
  ⟨rfl, .done 5 rfl rfl⟩

theorem removeWrap (n m k v out) : wrapped .groupRemove .groupRemoveInner n m k v out :=
  ⟨rfl, .done 5 rfl rfl⟩

-- Restore short lookup paths for long-lived locals without discarding
-- any register or changing the program counter.
theorem focus {s : Regs} {k : Nat} {v : Data} (h : s k = some v) :
    ∀ i, s i = put s k (some v) i := by
  intro i
  unfold put
  split
  · subst i; exact h
  rfl

theorem missLaw (n f) (k v : Key f) (raw) : miss n k v raw := by
  refine ⟨⟨⟨rfl, .done 35 rfl rfl⟩, removeWrap ..⟩, ?_, ?_⟩
  · cases f <;> exact ⟨⟨rfl, .more 7 rfl (.more 8 rfl (.done 30 rfl rfl))⟩, removeWrap ..⟩
  · exact ⟨⟨rfl, .more 7 rfl (.more 8 rfl (.done 40 rfl rfl))⟩, removeWrap ..⟩

theorem lastLaw (n f) (k v : Key f) (raw) : last n k v raw := by
  refine ⟨?_, ?_⟩
  · cases f <;> exact ⟨⟨rfl, .yes 40 rfl rfl
      (.no 22 rfl (Nat.not_lt_of_ge (Nat.succ_pos n)) (.done 10 rfl rfl))⟩, removeWrap ..⟩
  · exact ⟨⟨rfl, .more 7 rfl (.more 8 rfl (.more 9 rfl (.more 8 rfl (.no 35 rfl
      (Nat.not_lt_of_ge (Nat.succ_pos n)) (.done 10 rfl rfl)))))⟩,
      removeWrap ..⟩

theorem duplicateLaw (n f) (k v : Key f) (raw pos) : duplicate n k v raw pos := by
  cases f <;> exact ⟨⟨rfl, .more 6 rfl (.more 6 rfl (.more 7 rfl (.more 6 rfl (
    .same (focus (k := 1) (v := write n) rfl) (.more 10 rfl (.done 30 rfl rfl))))))⟩, insertWrap ..⟩

theorem treeDup (n f) (k v : Key f) (raw) :
    treeInsert n n 1 k v raw (present unit) := by
  cases f <;> exact ⟨⟨rfl, .more 6 rfl (.more 6 rfl (.more 8 rfl (.more 8 rfl (
    .same (focus (k := 1) (v := write n) rfl) (.more 9 rfl (.more 8 rfl (.more 12 rfl (.done 30 rfl rfl))))))))⟩, insertWrap ..⟩

theorem treeAdd (n f) (k v : Key f) (raw) (fits : n + 1 < 2 ^ 64) :
    treeInsert n (n + 1) 0 k v raw absent := by
  cases f <;> exact ⟨⟨rfl, .more 6 rfl (.more 6 rfl (.more 8 rfl (.more 8 rfl (.more 9 rfl (.more 8 rfl (
    .no 40 rfl (Nat.not_le_of_gt fits) (.done 9 rfl rfl)))))))⟩,
    insertWrap ..⟩

end TableProgress.Multi.Map
