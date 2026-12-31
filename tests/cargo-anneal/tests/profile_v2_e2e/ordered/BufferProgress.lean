-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BufferProgressSpec
import Init.RCases
import Init.Data.List.Lemmas

namespace TableProgress.Buffer
open Spec Point TableApi
open Dispatch (Data unit Regs put)

private def frame (s : Regs) (a it : Data) (slot : Nat) :=
  put (put (put s 1 (some handle)) 2 (some a)) slot (some it)

private theorem expose {s : Regs} {a it slot}
    (self : s 1 = some handle) (leaf : s 2 = some a) (cursor : s slot = some it) :
    ∀ i, s i = frame s a it slot i := by
  intro i
  unfold frame put
  split
  · subst i; exact cursor
  split
  · subst i; exact leaf
  split
  · subst i; exact self
  rfl

private def pc (back : Bool) : Nat := if back then 7 else 21
private def localIt (back : Bool) : Nat := if back then 18 else 45

-- One trip around either back edge consumes one index. next(None)
-- must still execute after the last push, even on the empty range.
private theorem loop (it a : Data) (back : Bool) (xs : List (Nat × Entry))
    (s : Regs) (past : List Event) (self : s 1 = some handle)
    (leaf : s 2 = some a) (cursor : s (localIt back) = some it) :
    Path .extendLeaf unit ⟨[], List.reverseAux (calls it a back xs) past⟩
      (pc back) s ⟨(calls it a back xs).map Event.result, past⟩ := by
  induction xs generalizing s past with
  | nil => cases back <;> exact .same (expose self leaf cursor) (.done 4 rfl)
  | cons p xs ih =>
    rcases p with ⟨i, x⟩
    let before := enqueue back x :: store x :: value x :: key x ::
      atIndex a i x :: next it back (present (.word i)) :: past
    cases back <;> refine .same (expose self leaf cursor) (.more 9 rfl ?_)
    · exact ih _ before rfl rfl rfl
    · exact ih _ before rfl rfl rfl

private theorem extend (a lo hi back xs) : Extend a lo hi back xs := by
  let r := span lo hi
  let past := [Event.mk .reserveData [bytes, .word (size xs)] unit,
    ⟨.pairLength, [a, .word lo, .word hi], .word (size xs)⟩,
    ⟨.reservePairs, [pairs, .word xs.length], unit⟩, ⟨.iterLength, [r], .word xs.length⟩]
  cases back with
  | false =>
    refine ⟨rfl, .more 8 rfl ?_⟩
    exact loop (iter r false) a false (order lo xs false) _ past rfl rfl rfl
  | true =>
    refine ⟨rfl, .more 7 rfl ?_⟩
    exact loop (iter r true) a true (order lo xs true) _ past rfl rfl rfl

private theorem chain (xs ys : List (Nat × Entry)) (seed : List Entry) :
    Copy false (xs ++ ys) seed = Copy false ys (Copy false xs seed) := by
  induction xs generalizing seed with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨i, x⟩; exact ih (x :: seed)

private theorem copy (lo : Nat) (xs seed : List Entry) :
    (numbered lo xs).length = xs.length ∧
    Copy true (numbered lo xs) seed = seed ++ xs ∧
    Copy false (numbered lo xs).reverse seed = xs ++ seed := by
  induction xs generalizing lo seed with
  | nil => exact ⟨rfl, (List.append_nil seed).symm, rfl⟩
  | cons x xs ih =>
    rw [numbered, List.length_cons, List.length_cons, (ih (lo + 1) seed).1]
    refine ⟨rfl, ?_, ?_⟩
    · rw [Copy, ite_eq_left rfl, (ih _ _).2.1, List.append_assoc]; rfl
    · rw [List.reverse_cons, chain, (ih _ _).2.2]; rfl

theorem completed (a lo hi back xs seed) (bound : lo + xs.length = hi) :
    Completed a lo hi back xs seed := by
  subst hi
  have ⟨len, asc, desc⟩ := copy lo xs seed
  refine ⟨extend .., ?_⟩
  cases back with
  | false => exact ⟨List.length_reverse.trans len, desc⟩
  | true => exact ⟨len, asc⟩

end TableProgress.Buffer
