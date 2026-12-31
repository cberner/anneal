-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPeekSpec
import MutBytes
import MutReturned

namespace MutCursor
open Spec
open Scan (Data absent present)

variable {a : Profile} {i : Image} {h : Home} {desc : Bool} {xs : List Entry}
  {d : Side} {l r u v : List Entry} {e : Entry}

theorem Take.nearest (take : Take d l r e u v) : neighbor d l r = some e := by
  cases take
  · rfl
  · rw [neighbor, List.getLast?_append]
    rfl

theorem Side.exhausted (spent : d.spent l r) : neighbor d l r = none := by
  cases d
  · change r = [] at spent
    rw [spent]
    rfl
  · change l = [] at spent
    rw [spent]
    rfl

theorem Seen.gives {allow moving pos out next log}
    (seen : Seen a i allow moving d pos l r out next u v log) :
    Gives a i (neighbor d l r) out := by
  cases seen with
  | endTree spent =>
    rw [Side.exhausted spent]
    exact .empty
  | row _ _ _ take read =>
    rw [take.nearest]
    exact .page read.1 read.2.1

private theorem read_owned {fixed bs} (typed : Point.typed fixed bs)
    (fits : bs.length < 2 ^ 64) : OwnedRead fixed bs := by
  have full : Fields.Slice bs 0 bs.length bs :=
    ⟨(Nat.zero_add _).symm, Nat.le_refl _,
      by rw [List.drop_zero, Nat.sub_zero, List.take_length]⟩
  exact ⟨Update.readSlice fixed _ _
      (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))) full fits,
    Point.decode fixed bs typed⟩

private theorem pair_size (mem : e ∈ xs) : e.1.length + e.2.length ≤ size xs := by
  induction mem with
  | head => exact Nat.le_add_right _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

-- Bound both owned ranges using only the buffer still held by the
-- cursor. A large new entry would already have forced an eager flush.
theorem Window.gives (w : Window a i h desc xs) (has : xs ≠ []) (mem : e ∈ xs) :
    Gives a i (some e) (present (copiedPair e)) := by
  have small := w.room.resolve_left has
  have fits : size xs < 2 ^ 64 := by
    apply Nat.lt_trans _ (show threshold < 2 ^ 64 by decide)
    cases desc
    · change size (h.left ++ xs) < threshold at small
      rw [size_append] at small
      exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) small
    · exact small
  have bound := Nat.lt_of_le_of_lt (pair_size mem) fits
  have typed := w.encoded e
  rw [Home.rows] at typed
  have types := typed (List.mem_append_left _ (List.mem_append_right _ mem))
  exact .copy (read_owned types.1 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound))
    (read_owned types.2 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound))

end MutCursor
