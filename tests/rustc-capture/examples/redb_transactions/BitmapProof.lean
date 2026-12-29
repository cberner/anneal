-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapClient
import Init.Data.Nat.Lemmas

namespace MVCC.BitmapOps

theorem search : Search := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem access : Access := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem below (i : Nat) (lt : i < 64) : choice i = some 13 := by
  change some (if i = 64 then 14 else 13) = _
  rw [ite_eq_right (Nat.ne_of_lt lt)]

theorem exhausted : choice 64 = some 14 := rfl

theorem last (w : Word) (i n : Nat) :
    let j := trailing w i n
    j = i + n ∨ j < i + n ∧ w j = false := by
  induction n generalizing i with
  | zero => exact .inl rfl
  | succ n ih =>
    dsimp only [trailing]
    cases e : w i with
    | false => exact .inr ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_succ_self _), e⟩
    | true =>
      have a := ih (i + 1)
      rw [Nat.add_right_comm i 1 n] at a
      exact a

theorem miss {leaf : Plane} {q i : Nat} (h : fromWord leaf q = some i) :
    atBit leaf i = false := by
  have a := last (leaf q) 0 64
  dsimp only at a
  rw [Nat.zero_add] at a
  dsimp only [fromWord] at h
  unfold atBit
  cases a with
  | inl all =>
    rw [all, exhausted] at h
    cases h
  | inr hit =>
    let n := trailing (leaf q) 0 64
    have div : (q * 64 + n) / 64 = q := by
      rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 64),
        Nat.div_eq_of_lt hit.1, Nat.add_zero]
    rw [below _ hit.1] at h
    rw [← Option.some.inj h, div, Nat.mul_add_mod_of_lt hit.1]
    exact hit.2

theorem leafHit (leaf : Plane) (hints : List Plane) (q i : Nat)
    (h : descend leaf q hints = some i) : atBit leaf i = false := by
  induction hints generalizing q with
  | nil => exact miss h
  | cons x xs ih =>
    rw [descend] at h
    cases e : fromWord x q with
    | none => rw [e] at h; cases h
    | some next => rw [e] at h; exact ih next h

theorem same (a : Grid) (p : M1.Page) (set : Bool) :
    used (put a p set) p = set := by
  unfold used atBit put
  rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
  cases set <;> simp only [edit, ite_true, Bool.false_eq_true, ite_false,
    decide_true, Bool.or_true, Bool.not_true, Bool.and_false]

theorem different (a : Grid) (p b : M1.Page) (set : Bool) (ne : b ≠ p) :
    used (put a p set) b = used a b := by
  unfold used atBit put
  cases decEq b.region p.region with
  | isFalse h => rw [ite_eq_right (fun e => h e.1)]
  | isTrue region =>
    cases decEq b.order p.order with
    | isFalse h => rw [ite_eq_right (fun e => h e.2.1)]
    | isTrue order =>
      cases decEq (b.index / 64) (p.index / 64) with
      | isFalse h => rw [ite_eq_right (fun e => h e.2.2)]
      | isTrue word =>
        have bit : b.index % 64 ≠ p.index % 64 := by
          intro eq
          have i : b.index = p.index := by
            have reconstruct := Nat.div_add_mod b.index 64
            rw [word, eq, Nat.div_add_mod] at reconstruct
            exact reconstruct.symm
          apply ne
          change M1.Page.mk b.region b.index b.order = _
          rw [region, order, i]
        rw [ite_eq_left ⟨region, order, word⟩]
        unfold edit
        rw [decide_eq_false bit]
        cases set <;> simp only [Bool.false_eq_true, ite_false, ite_true,
          Bool.not_false, Bool.or_false, Bool.and_true]

theorem law : Law :=
  ⟨search, access, below, exhausted, fun a p =>
    ⟨fun hints h => leafHit _ hints 0 _ h,
      fun set => ⟨same a p set, fun b => different a p b set⟩⟩⟩

end MVCC.BitmapOps
