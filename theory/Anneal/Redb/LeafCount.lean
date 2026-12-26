-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Decode

@[expose] public section

namespace Anneal.Redb

/-- A successfully decoded column has one item per pair in its header.
Zero-width and repeated offsets still account for a whole item. -/
theorem column_length {raw : Bytes} {width : Option Nat}
    {n table start last : Nat} {xs : List Bytes}
    (h : readColumn raw width n table start = some (xs, last)) :
    xs.length = n := by
  induction n generalizing table start xs with
  | zero => cases h; rfl
  | succ n ih =>
    let stop := match width with
      | some w => some (start + w)
      | none => readWord raw table 4
    change (match stop with
      | none => none
      | some pos => if start ≤ pos ∧ pos ≤ raw.length then
          match readColumn raw width n (table + 4) pos with
          | none => none
          | some (rest, finish) =>
            some (((raw.drop start).take (pos - start)) :: rest, finish)
        else none) = some (xs, last) at h
    cases e : stop with
    | none => rw [e] at h; cases h
    | some pos =>
      rw [e] at h
      dsimp only at h
      cases (inferInstance : Decidable (start ≤ pos ∧ pos ≤ raw.length)) with
      | isTrue ok =>
        rw [ite_eq_left ok] at h
        cases t : readColumn raw width n (table + 4) pos with
        | none => rw [t] at h; cases h
        | some pair =>
          cases pair with
          | mk rest finish =>
            rw [t] at h
            cases h
            exact congrArg Nat.succ (ih t)
      | isFalse bad => rw [ite_eq_right bad] at h; cases h

private theorem zip_length {xs ys : List Bytes} {n : Nat}
    (hx : xs.length = n) (hy : ys.length = n) : (xs.zip ys).length = n := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => cases hx
  | succ n ih =>
    cases xs with
    | nil => cases hx
    | cons _ _ =>
      cases ys with
      | nil => cases hy
      | cons _ _ => exact congrArg Nat.succ (ih (Nat.succ.inj hx) (Nat.succ.inj hy))

/-- Recover the exact key and value columns decoded from a leaf page.
The header count is the number of rows, for both fixed and variable widths. -/
theorem leaf_columns {fmt : Layout} {raw : Bytes} {rows : List Entry}
    (h : decodePage fmt raw = some (.leaf rows)) :
    ∃ ks vs last finish,
      readWord raw 2 2 = some rows.length ∧
      readColumn raw fmt.keyWidth rows.length 4
          (4 + offsets fmt.keyWidth rows.length + offsets fmt.valueWidth rows.length) =
        some (ks, last) ∧
      readColumn raw fmt.valueWidth rows.length (4 + offsets fmt.keyWidth rows.length) last =
        some (vs, finish) ∧
      rows = ks.zip vs := by
  unfold decodePage at h
  cases tag : readWord raw 0 1 with
  | none => rw [tag] at h; cases h
  | some t =>
    rw [tag] at h
    cases t with
    | zero => cases h
    | succ t =>
      cases t with
      | zero =>
        cases count : readWord raw 2 2 with
        | none => rw [count] at h; cases h
        | some n =>
          rw [count] at h
          change (match readColumn raw fmt.keyWidth n 4
              (4 + offsets fmt.keyWidth n + offsets fmt.valueWidth n) with
            | none => none
            | some (ks, last) =>
              match readColumn raw fmt.valueWidth n (4 + offsets fmt.keyWidth n) last with
              | none => none
              | some (vs, _) => some (Page.leaf (ks.zip vs))) = some (Page.leaf rows) at h
          cases keys : readColumn raw fmt.keyWidth n 4
              (4 + offsets fmt.keyWidth n + offsets fmt.valueWidth n) with
          | none => rw [keys] at h; cases h
          | some pair =>
            cases pair with
            | mk ks last =>
              rw [keys] at h
              dsimp only at h
              cases values : readColumn raw fmt.valueWidth n
                  (4 + offsets fmt.keyWidth n) last with
              | none => rw [values] at h; cases h
              | some pair =>
                cases pair with
                | mk vs finish =>
                  rw [values] at h
                  cases h
                  rw [zip_length (column_length keys) (column_length values)]
                  exact ⟨ks, vs, last, finish, rfl, keys, values, rfl⟩
      | succ t =>
        cases t with
        | succ _ => cases h
        | zero =>
          cases count : readWord raw 2 2 with
          | none => rw [count] at h; cases h
          | some n =>
            rw [count] at h
            let children := 8 + 16 * (n + 1)
            let table := children + 8 * (n + 1)
            change (match readChildren raw (n + 1) children,
                readColumn raw fmt.keyWidth n table (table + offsets fmt.keyWidth n) with
              | some ps, some (ks, _) => some (Page.branch ps ks)
              | _, _ => none) = some (Page.leaf rows) at h
            cases cs : readChildren raw (n + 1) children with
            | none => rw [cs] at h; cases h
            | some ps =>
              rw [cs] at h
              cases col : readColumn raw fmt.keyWidth n table
                  (table + offsets fmt.keyWidth n) with
              | none => rw [col] at h; cases h
              | some pair => cases pair; rw [col] at h; cases h

theorem leaf_count {fmt : Layout} {raw : Bytes} {rows : List Entry}
    (h : decodePage fmt raw = some (.leaf rows)) :
    readWord raw 2 2 = some rows.length := by
  let ⟨_, _, _, _, count, _⟩ := leaf_columns h
  exact count

end Anneal.Redb
