-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiResizeSpec
import MultiEdit

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi


theorem arguments {s : Regs} {n : Nat} {a b : Data}
    (h : s 1 = some (write n)) (i : s 2 = some a) (j : s 3 = some b) :
    ∀ x, s x = put (put (put s 1 (some (write n))) 2 (some a)) 3 (some b) x := by
  intro x
  unfold put
  split
  · subst x; exact j
  split
  · subst x; exact i
  split
  · subst x; exact h
  rfl

theorem singleLaw (n f) (k v : Key f) (req cap) (fits : n + 1 < 2 ^ 64) :
    singleton n k v req cap := by
  constructor
  · intro small
    cases f <;> exact ⟨⟨rfl, .more 6 rfl (.more 6 rfl (.more 8 rfl (.more 4 rfl (
      .no 8 rfl (of_decide_eq_false rfl) (.yes 2 rfl small (
      .more 8 rfl (.more 8 rfl (.no 27 rfl (Nat.not_le_of_gt fits) (.done 9 rfl rfl)))))))))⟩,
      insertWrap ..⟩
  · intro large
    cases f <;> exact ⟨⟨rfl, .more 6 rfl (.more 6 rfl (.more 8 rfl (.more 4 rfl (
      .no 8 rfl (of_decide_eq_false rfl) (.no 2 rfl large (
      .more 8 rfl (.more 8 rfl (.more 8 rfl (.no 24 rfl (Nat.not_le_of_gt fits) (.done 9 rfl rfl))))))))))⟩,
      insertWrap ..⟩

theorem promotionLaw (n f) (k v : Key f) (raw pos m len req cap)
    (fits : n + 1 < 2 ^ 64) (countOk : m+1 < 2 ^ 64)
    (bytesOk : len + (bytes f v).length < 2 ^ 64) :
    promotion n k v raw pos m len req cap := by
  constructor
  · intro large
    cases f <;> exact ⟨⟨rfl, .more 6 rfl (.more 6 rfl (.more 8 rfl (.more 8 rfl (
      .same (arguments (n := n) rfl rfl rfl) (
      .no 15 rfl (Nat.not_le_of_gt countOk) (.no 5 rfl (Nat.not_le_of_gt bytesOk)
      (.no 5 rfl (Nat.not_le_of_gt bytesOk) (.no 6 rfl (of_decide_eq_false rfl)
      (.no 2 rfl large (.same (arguments (n := n) rfl rfl rfl) (
      .more 10 rfl (.more 6 rfl (.more 6 rfl (.yes 20 rfl rfl
      (.more 10 rfl (.more 4 rfl (.no 12 rfl (Nat.not_le_of_gt fits)
      (.done 9 rfl rfl))))))))))))))))))⟩, insertWrap ..⟩
  · intro small _
    cases f <;> exact ⟨⟨rfl, .more 6 rfl (.more 6 rfl (.more 8 rfl (.more 8 rfl (
      .same (arguments (n := n) rfl rfl rfl) (
      .no 15 rfl (Nat.not_le_of_gt countOk) (.no 5 rfl (Nat.not_le_of_gt bytesOk)
      (.no 5 rfl (Nat.not_le_of_gt bytesOk) (.no 6 rfl (of_decide_eq_false rfl)
      (.yes 2 rfl small (.same (arguments (n := n) rfl rfl rfl) (
      .more 4 rfl (.more 10 rfl (.more 6 rfl (.more 6 rfl (.yes 20 rfl rfl
      (.more 10 rfl (.more 4 rfl (.no 12 rfl (Nat.not_le_of_gt fits)
      (.done 9 rfl rfl)))))))))))))))))))⟩, insertWrap ..⟩

end TableProgress.Multi.Map
