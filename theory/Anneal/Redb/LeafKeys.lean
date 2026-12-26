-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Retained
public import Anneal.Redb.BinarySearch

@[expose] public section

namespace Anneal.Redb.BinarySearch
open Anneal.Redb.Retained

/-- The checked interval for one call to `LeafAccessor::key_unchecked`.
A zero-width key has equal start and end. -/
def KeyInterval (raw : Bytes) (pos : Nat → Option Nat) (i : Nat) (key : Bytes) : Prop :=
  ∃ lo hi, pos i = some lo ∧ pos (i + 1) = some hi ∧ lo ≤ hi ∧ hi ≤ raw.length ∧
    key = (raw.drop lo).take (hi - lo)

private theorem column_key {raw : Bytes} {w : Option Nat} {table base n i cursor last a : Nat}
    {ks : List Bytes} {key : Bytes}
    (start : boundary raw w table base cursor = some a)
    (column : readColumn raw w n (table + 4 * cursor) a = some (ks,last))
    (atKey : readAt ks i = some key) :
    KeyInterval raw (boundary raw w table base) (cursor+i) key := by
  induction n generalizing cursor a ks i with
  | zero => cases column; cases atKey
  | succ n ih =>
    let stop := match w with
      | some d => some (a+d)
      | none => readWord raw (table + 4 * cursor) 4
    change (match stop with
      | none => none
      | some b => if a ≤ b ∧ b ≤ raw.length then
          match readColumn raw w n (table + 4 * cursor + 4) b with
          | none => none
          | some (rest, finish) =>
            some (((raw.drop a).take (b-a)) :: rest, finish)
        else none) = some (ks,last) at column
    cases finish : stop with
    | none => rw [finish] at column; cases column
    | some b =>
      have next : boundary raw w table base (cursor+1) = some b := by
        unfold stop at finish
        cases w with
        | none => exact finish
        | some d =>
          change some (base + d * cursor) = some a at start
          change some (base + d * Nat.succ cursor) = some b
          rw [Nat.mul_succ, ← Nat.add_assoc, Option.some.inj start]
          exact finish
      rw [finish] at column
      dsimp only at column
      cases (inferInstance : Decidable (a ≤ b ∧ b ≤ raw.length)) with
      | isTrue ok =>
        rw [ite_eq_left ok] at column
        cases tail : readColumn raw w n (table + 4 * cursor + 4) b with
        | none => rw [tail] at column; cases column
        | some pair =>
          cases pair with
          | mk rest endPos =>
            rw [tail] at column
            cases column
            cases i with
            | zero =>
              cases atKey
              exact ⟨a, b, start, next, ok.1, ok.2, rfl⟩
            | succ i =>
              have shifted : table + 4 * (cursor+1) = table + 4 * cursor + 4 := by
                rw [Nat.mul_succ, Nat.add_assoc]
              rw [← shifted] at tail
              have found := ih (i := i) next tail atKey
              rw [Nat.succ_add] at found
              exact found
      | isFalse bad => rw [ite_eq_right bad] at column; cases column

private theorem unzip {ks vs : List Bytes} {n : Nat}
    (a : ks.length = n) (b : vs.length = n) : keys (ks.zip vs) = ks := by
  induction n generalizing ks vs with
  | zero =>
    cases ks with
    | nil => rfl
    | cons _ _ => cases a
  | succ n ih =>
    cases ks with
    | nil => cases a
    | cons k ks =>
      cases vs with
      | nil => cases b
      | cons v vs => exact congrArg (List.cons k) (ih (Nat.succ.inj a) (Nat.succ.inj b))

/-- The decoder's row agrees byte for byte with the two position lookups
used by redb's leaf accessor, for either representation of each column. -/
theorem key_interval {fmt : Layout} {raw : Bytes} {xs : List Entry} {i : Nat} {key : Bytes}
    (decode : decodePage fmt raw = some (.leaf xs)) (atKey : readAt (keys xs) i = some key) :
    KeyInterval raw (keyPositions fmt raw (keys xs).length) i key := by
  let ⟨ks, vs, last, finish, _, col, vals, rows⟩ := leaf_columns decode
  have len := column_length col
  have values := column_length vals
  have matchKeys : keys xs = ks := by rw [rows]; exact unzip len values
  rw [matchKeys] at atKey
  rw [matchKeys, len]
  let base := 4 + offsets fmt.keyWidth xs.length + offsets fmt.valueWidth xs.length
  have first : boundary raw fmt.keyWidth 4 base 0 = some base := by
    cases fmt.keyWidth <;> rfl
  have found := column_key (i := i) first col atKey
  rw [Nat.zero_add] at found
  exact found

end Anneal.Redb.BinarySearch
