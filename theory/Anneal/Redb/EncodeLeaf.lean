-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Encode

@[expose] public section

namespace Anneal.Redb.Encode

open Anneal.InitLemmas

/-!
The raw leaf builder writes a four-byte header, both end tables if present,
then the keys and the values. The key column's end is the origin of the
value column, including when either has length zero.
-/

def header (kind : Nat) (flags : UInt8) (n : Nat) : Bytes :=
  word 1 kind ++ ([flags] ++ word 2 n)

theorem header_length (kind flags n) : (header kind flags n).length = 4 := by
  rw [header, List.length_append, List.length_append, word_length, word_length]
  rfl

theorem read_header {kind n : Nat} {flags : UInt8} {raw : Bytes}
    (valid : kind < 256) (count : n ≤ 65535)
    (atHeader : At raw 0 (header kind flags n)) :
    readWord raw 0 1 = some kind ∧ readWord raw 2 2 = some n := by
  rw [header] at atHeader
  have endAt := atHeader.right.right
  rw [word_length] at endAt
  exact ⟨atHeader.left.word_read valid, endAt.word_read (Nat.lt_succ_of_le count)⟩

def column (f : Entry → Bytes) (rows : List Entry) := rows.map f

theorem column_length (f rows) : (column f rows).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem column_width {f : Entry → Bytes} {w : Option Nat} {rows : List Entry}
    (h : ∀ r, r ∈ rows → widthOk w (f r)) :
    ∀ x, x ∈ column f rows → widthOk w x := by
  induction rows with
  | nil => intro x hx; cases hx
  | cons r rs ih =>
    intro x hx
    change x ∈ f r :: column f rs at hx
    cases hx with
    | head => exact h r (.head _)
    | tail _ hy => exact ih (fun y m => h y (.tail r m)) x hy

theorem columns_zip (rows : List Entry) :
    (column Prod.fst rows).zip (column Prod.snd rows) = rows := by
  induction rows with
  | nil => rfl
  | cons r _ ih => exact congrArg (List.cons r) ih

theorem columns_size (rows : List Entry) :
    (data (column Prod.fst rows)).length + (data (column Prod.snd rows)).length =
      payloadBytes rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change (r.1 ++ data (column Prod.fst rs)).length +
      (r.2 ++ data (column Prod.snd rs)).length = r.1.length + r.2.length + payloadBytes rs
    rw [List.length_append, List.length_append, Nat.add_assoc, ← Nat.add_assoc _ r.2.length,
      Nat.add_comm _ r.2.length, Nat.add_assoc r.2.length, ih, Nat.add_assoc]

def leaf (fmt : Layout) (flags : UInt8) (rows : List Entry) : Bytes :=
  let ks := column Prod.fst rows
  let vs := column Prod.snd rows
  let start := 4 + offsets fmt.keyWidth rows.length + offsets fmt.valueWidth rows.length
  header 1 flags rows.length ++ (table fmt.keyWidth start ks ++
    (table fmt.valueWidth (start + (data ks).length) vs ++ (data ks ++ data vs)))

theorem leaf_size (fmt flags rows) : (leaf fmt flags rows).length =
    leafBytes fmt rows.length (payloadBytes rows) := by
  dsimp only [leaf]
  rw [List.length_append, header_length, List.length_append, table_length,
    List.length_append, table_length, List.length_append, columns_size,
    column_length, column_length, leafBytes, Nat.add_assoc, Nat.add_assoc]

/-- The fixed-width case does not require a bound on the page size.
Only end offsets actually written to a table must fit in a u32. -/
def LeafLimits (fmt : Layout) (rows : List Entry) : Prop :=
  let start := 4 + offsets fmt.keyWidth rows.length + offsets fmt.valueWidth rows.length
  Fits fmt.keyWidth (start + (data (column Prod.fst rows)).length) ∧
    Fits fmt.valueWidth (start + payloadBytes rows)

private theorem join_leaf {raw : Bytes} {fmt : Layout} {n stop finish : Nat}
    {ks vs : List Bytes} (kind : readWord raw 0 1 = some 1)
    (size : readWord raw 2 2 = some n)
    (keyRead : readColumn raw fmt.keyWidth n 4
      (4 + offsets fmt.keyWidth n + offsets fmt.valueWidth n) = some (ks, stop))
    (valRead : readColumn raw fmt.valueWidth n (4 + offsets fmt.keyWidth n) stop =
      some (vs, finish)) :
    decodePage fmt raw = some (.leaf (ks.zip vs)) := by
  rw [decodePage, kind, size]
  change (match readColumn raw fmt.keyWidth n 4
      (4 + offsets fmt.keyWidth n + offsets fmt.valueWidth n) with
    | none => none
    | some (xs, last) =>
      match readColumn raw fmt.valueWidth n (4 + offsets fmt.keyWidth n) last with
      | none => none
      | some (ys, _) => some (Page.leaf (xs.zip ys))) = _
  rw [keyRead]
  dsimp only
  rw [valRead]

theorem read_leaf {fmt : Layout} {rows : List Entry} (flags : UInt8) (tail : Bytes)
    (count : rows.length ≤ 65535)
    (widths : ∀ r, r ∈ rows → widthOk fmt.keyWidth r.1 ∧ widthOk fmt.valueWidth r.2)
    (limits : LeafLimits fmt rows) :
    decodePage fmt (leaf fmt flags rows ++ tail) = some (.leaf rows) := by
  let fields := At.beginning (leaf fmt flags rows) tail
  dsimp only [leaf] at fields
  let ⟨kind, size⟩ := read_header (by decide) count fields.left
  have kt := fields.right
  rw [header_length] at kt
  have vt := kt.right
  rw [table_length, column_length] at vt
  have bytes := vt.right
  rw [table_length, column_length] at bytes
  have keyRead := read_column (w := fmt.keyWidth)
    (column_width (f := Prod.fst) (rows := rows) (fun r h => (widths r h).1))
    (fun _ => kt.left) bytes.left limits.1
  have vlim := limits.2
  rw [← columns_size, ← Nat.add_assoc] at vlim
  have valRead := read_column (w := fmt.valueWidth)
    (column_width (f := Prod.snd) (rows := rows) (fun r h => (widths r h).2))
    (fun _ => vt.left) bytes.right vlim
  rw [column_length] at keyRead valRead
  have assembled := join_leaf (fmt := fmt) kind size keyRead valRead
  rw [columns_zip] at assembled
  exact assembled

end Anneal.Redb.Encode
