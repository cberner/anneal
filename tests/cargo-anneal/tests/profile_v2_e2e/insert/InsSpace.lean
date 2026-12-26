-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadBase

@[expose] public section

namespace Insert.Space

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

/-- The fixed-width columns have no per-pair end pointer. -/
def lane (w : Option Nat) := if w.isNone then 4 else 0

abbrev changeBytes (fmt : Layout) (k v : Nat) :=
  k + v + lane fmt.keyWidth + lane fmt.valueWidth

/-- Exact branches of LeafMutator::sufficient_insert_inplace_space. -/
def allowed (n order pos limit used extra : Nat) : Bool :=
  if n ≥ 65535 then false
  else if 0 < order ∧ pos < n then false
  else if 4294967295 < used + extra then false
  else decide (extra ≤ limit - used)

def occupied (fmt : Layout) (rows : List Entry) :=
  leafBytes fmt rows.length (payloadBytes rows)

private theorem step (w : Option Nat) (n : Nat) :
    offsets w (n + 1) = offsets w n + lane w := by
  cases w with
  | some _ => rfl
  | none => exact Nat.mul_succ 4 n

private theorem payload (xs ys : List Entry) (e : Entry) :
    payloadBytes (xs ++ e :: ys) = e.1.length + e.2.length + payloadBytes (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    change v.1.length + v.2.length + payloadBytes (xs ++ e :: ys) =
      e.1.length + e.2.length + (v.1.length + v.2.length + payloadBytes (xs ++ ys))
    rw [ih,← Nat.add_assoc,Nat.add_comm (v.1.length + v.2.length),Nat.add_assoc]

theorem length (xs ys : List Entry) (e : Entry) :
    (xs ++ e :: ys).length = (xs ++ ys).length + 1 := by
  rw [List.length_append,List.length_cons,List.length_append,Nat.add_assoc]

private theorem exchange (a b c d : Nat) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [Nat.add_assoc,← Nat.add_assoc b,Nat.add_comm b c,Nat.add_assoc c,Nat.add_assoc a c]

/-- The code's delta is the difference between *logical* leaf lengths,
including both optional offset tables. Insertion can be at any gap. -/
theorem increase (fmt : Layout) (xs ys : List Entry) (e : Entry) :
    occupied fmt (xs ++ e :: ys) =
      occupied fmt (xs ++ ys) + changeBytes fmt e.1.length e.2.length := by
  unfold occupied leafBytes changeBytes
  rw [length,step,step,payload,← Nat.add_assoc 4,
    exchange (4 + _) (lane fmt.keyWidth),exchange (4 + _ + _) (_ + _)]
  rw [Nat.add_comm (_ + _ : Nat) (payloadBytes (xs ++ ys)),exchange (4 + _ + _)]
  rw [Nat.add_comm (lane _) _,Nat.add_assoc,Nat.add_comm (lane fmt.valueWidth),
    ← Nat.add_assoc _ (lane fmt.keyWidth),← Nat.add_assoc _ (payloadBytes _)]

theorem conditions {n order pos limit used extra : Nat} (fit : used ≤ limit) :
    allowed n order pos limit used extra = true ↔
      n+1 ≤ 65535 ∧ (0 < order → n ≤ pos) ∧ used + extra ≤ 4294967295 ∧ used + extra ≤ limit := by
  unfold allowed
  cases Decidable.em (n ≥ 65535) with
  | inl full =>
    rw [ite_eq_left full]
    exact ⟨(fun f => by cases f),fun h => False.elim (Nat.not_lt_of_ge full h.1)⟩
  | inr space =>
    rw [ite_eq_right space]
    have room : n+1 ≤ 65535 := Nat.lt_of_not_ge space
    cases Decidable.em (0 < order ∧ pos < n) with
    | inl middle =>
      rw [ite_eq_left middle]
      exact ⟨(fun f => by cases f),fun h => False.elim (Nat.not_lt_of_ge (h.2.1 middle.1) middle.2)⟩
    | inr endOnly =>
      rw [ite_eq_right endOnly]
      have rule : 0 < order → n ≤ pos := fun big => Nat.le_of_not_lt fun h => endOnly ⟨big,h⟩
      cases Decidable.em (4294967295 < used + extra) with
      | inl many =>
        rw [ite_eq_left many]
        exact ⟨(fun f => by cases f),fun h => False.elim (Nat.not_lt_of_ge h.2.2.1 many)⟩
      | inr few =>
        rw [ite_eq_right few]
        constructor
        · intro result
          have h := Nat.add_le_add_left (of_decide_eq_true result) used
          rw [Nat.add_sub_of_le fit] at h
          exact ⟨room,rule,Nat.le_of_not_lt few,h⟩
        · intro h
          apply decide_eq_true
          exact Nat.le_of_add_le_add_left
            ((Nat.add_sub_of_le fit).symm ▸ h.2.2.2 : used + extra ≤ used + (limit - used))

end Insert.Space
