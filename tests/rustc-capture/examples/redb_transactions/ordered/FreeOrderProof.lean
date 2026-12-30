-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FreeOrderClient
import BitmapPoolProof

namespace MVCC.FreeOrder
open Pages BitmapOps MergePlan RollbackOps FileSpace

variable {a : Grid} {l : Region} {r i d fuel : Nat} {xs : Pool} {p q : M1.Page}

theorem apart (ps : xs.Pairwise M1.separate) (left : p ∈ xs) (right : q ∈ xs) :
    p = q ∨ M1.separate p q := by
  induction xs with
  | nil => cases left
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ps
    rcases List.mem_cons.mp left with rfl | h
    · rcases List.mem_cons.mp right with rfl | h'
      · exact .inl rfl
      · exact .inr (first _ h')
    · rcases List.mem_cons.mp right with rfl | h'
      · exact .inr (Buddy.symm (first _ h))
      · exact ih rest h h'

theorem crossing (r i d : Nat) : contains (block r i d) r i := by
  have pos := Nat.two_pow_pos d
  refine ⟨rfl, Nat.div_mul_le_self i _, ?_⟩
  change i < (i / 2 ^ d + 1) * 2 ^ d
  exact Nat.lt_of_not_ge fun bad =>
    Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le pos).mpr bad)

theorem cell (hit : contains p r i) : block r i p.order = p := by
  have same : i / 2 ^ p.order = p.index := Nat.div_eq_of_lt_le hit.2.1 hit.2.2
  rw [block, same, ← hit.1]

theorem found (listed : BitmapPool.Lists a xs) (hit : seek a l r i d fuel = some p) :
    p ∈ xs ∧ contains p r i := by
  induction fuel generalizing d with
  | zero => cases hit
  | succ n ih =>
    rw [seek] at hit
    split at hit
    · split at hit
      · exact ih hit
      · rename_i clear
        cases hit
        exact ⟨(listed _).mp (Bool.eq_false_iff.mpr clear), crossing _ _ _⟩
    · exact ih hit

theorem missing (ok : Valid a l r xs) (noneAt : seek a l r i d fuel = none)
    (mem : p ∈ xs) (hit : contains p r i) (lo : d ≤ p.order) (hi : p.order < d + fuel) :
    False := by
  induction fuel generalizing d with
  | zero => exact Nat.not_lt_of_ge lo hi
  | succ n ih =>
    have bit := (ok.listed p).mpr mem
    rcases Nat.eq_or_lt_of_le lo with same | later
    · have fits := ok.inside p hit.1 bit
      rw [same, seek, cell hit, ite_eq_left fits.2.2.2.2.2.2, bit] at noneAt
      cases noneAt
    · rw [Nat.add_succ, ← Nat.succ_add] at hi
      apply ih (d := d + 1) _ later hi
      rw [seek] at noneAt
      split at noneAt
      · split at noneAt
        · exact noneAt
        · cases noneAt
      · exact noneAt

theorem law : Law := by
  intro a l r xs ok i
  cases eq : find a l r i with
  | none =>
    have empty : ¬unused xs r i := by
      rintro ⟨p, mem, hit⟩
      have fit := ok.inside p hit.1 ((ok.listed p).mpr mem)
      apply missing ok eq mem hit (Nat.zero_le _)
      rw [Nat.zero_add]
      exact Nat.lt_succ_of_le fit.2.2.2.2.2.1
    exact ⟨⟨fun _ => empty, fun _ => rfl⟩, fun p =>
      ⟨(fun bad => by cases bad), fun h => False.elim (empty ⟨p, h⟩)⟩⟩
  | some p =>
    have got := found ok.listed eq
    refine ⟨⟨(fun bad => by cases bad), fun bad => False.elim (bad ⟨p, got⟩)⟩, ?_⟩
    intro q
    refine ⟨fun h => Option.some.inj h ▸ got, ?_⟩
    rintro ⟨mem, same, fromQ, toQ⟩
    rcases apart ok.separate got.1 mem with h | bad
    · exact congrArg some h
    · obtain ⟨atR, fromP, toP⟩ := got.2
      exact False.elim (bad.elim (fun ne => ne (atR.trans same.symm))
        (fun sep => sep.elim (Nat.not_le_of_lt (Nat.lt_of_le_of_lt fromQ toP))
          (Nat.not_le_of_lt (Nat.lt_of_le_of_lt fromP toQ))))

end MVCC.FreeOrder
