-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimGridClient
import ExtendGridProof
import FileGrowthProof
import ReservationProof

namespace MVCC.ClaimGrid
open Buddy (whole left right)
open BitmapOps BitmapPool FileGrowth ExtendGrid Reservation
open RollbackOps (contains)
open RollbackOps.SpaceProof (openAt parts cleared marked release)

variable {f : Format} {x : Layout} {a b c : Grid} {p q : M1.Page}
variable {r i z d n : Nat} {low : Bool}

private theorem exchange (A B C : Prop) : (A ∨ B) ∨ C ↔ (A ∨ C) ∨ B := by
  rw [or_assoc, or_assoc, or_comm (a := B) (b := C)]

private theorem divide (a : Grid) (z j k : Nat) :
    openAt a r i ∨ contains (whole z j k) r i ↔
      openAt (BitmapOps.put a (right z j k) false) r i ∨ contains (left z j k) r i := by
  rw [parts, cleared, exchange, or_assoc]

theorem take (hit : Take a p b) :
    openAt a r i ↔ openAt b r i ∨ contains p r i := by
  induction hit with
  | hit found => exact (marked (leafHit _ _ 0 _ found)).symm
  | split _ ih => exact ih.trans (divide _ _ _ _)

theorem rank (best : Rank a z d n p b) :
    openAt a r i ↔ openAt b r i ∨ contains p r i := by
  induction best with
  | initial first => exact take first
  | improve _ _ hit _ give ih =>
    rw [ih, take hit, release give, exchange]
  | retain _ _ hit _ give ih =>
    rw [ih, take hit, release give]

theorem split (cut : Split a p b q) :
    openAt a r i ∨ contains p r i ↔ openAt b r i ∨ contains q r i := by
  induction cut with
  | done => exact Iff.rfl
  | divide _ ih => exact (divide _ _ _ _).trans ih

theorem positions (pick : Pick a low p b) : Positions a b p := by
  intro r i
  cases pick with
  | normal hit => exact take hit
  | lowest best cut => exact (rank best).trans (split cut)

theorem ends (old : Below f a n) (record : Positions a b p) :
    p.stop ≤ f.capacity ∧ last f p ≤ n := by
  have fit : Below f (BitmapOps.put b p false) n := by
    apply bounded
    intro r i openBit
    exact prefixFree old ((record _ _).mpr (cleared.mp openBit))
  exact fit p (same _ _ _)

-- The initial header occupies one page. The end of a block also
-- counts each region header up to and including its own.
theorem endAt (f : Format) (i pages : Nat) :
    f.size + i * ((f.header + f.capacity) * f.size) +
      (f.header * f.size + pages * f.size) =
    (1 + (i + 1) * f.header + (i * f.capacity + pages)) * f.size := by
  rw [← Nat.mul_assoc, Nat.mul_add, Nat.succ_mul]
  simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  rw [Nat.add_left_comm (i * f.capacity * f.size) (f.header * f.size)]

theorem endBytes (f : Format) (p : M1.Page) :
    Buddy.stop (geometry f).layout p =
      (1 + (p.region + 1) * f.header + last f p) * f.size := by
  rw [Buddy.end_offset]
  exact endAt f p.region p.stop

theorem located (proper : x.proper f) (cap : f.capacity ≤ 1048576)
    (count : x.count ≤ 1048576) (bound : p.stop ≤ f.capacity) (limit : last f p ≤ x.slots f) :
    Located f x p := by
  have region : p.region < x.count := by
    apply Nat.lt_of_not_ge
    intro ge
    have le := (columns proper _).mp ge
    have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (Pages.positive p)
    exact Nat.not_le_of_lt (Nat.lt_add_of_pos_right pos) (Nat.le_trans limit le)
  have small := Nat.le_trans bound cap
  have order : p.order ≤ 20 := by
    apply Nat.le_of_not_gt
    intro large
    have size : 2 ^ p.order ≤ p.stop := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact Nat.not_le_of_lt (by decide : 1048576 < 2 ^ 21)
      (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1) large) (Nat.le_trans size small))
  refine ⟨limit, region, ⟨Nat.lt_of_lt_of_le region count, order, small⟩, ?_, ?_⟩
  · change f.header * f.size + p.stop * f.size ≤ (f.header + f.capacity) * f.size
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _
  · rw [endBytes]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ region) _) limit)

theorem law : Law := by
  intro f x a low p b proper cap count old pick
  have kept := positions pick
  have e := ends old kept
  exact ⟨located proper cap count e.1 e.2, kept,
    bounded fun r i bit => prefixFree old ((kept r i).mpr (.inl bit))⟩

end MVCC.ClaimGrid
