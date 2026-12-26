-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.EncodeLeaf
public import Anneal.Redb.Extents

@[expose] public section

namespace Anneal.Redb.Encode

open Anneal.InitLemmas

/-!
A branch with n separators has n+1 checksums and n+1 page numbers.
The page store validates the checksums. Tree navigation reads only the
child numbers and the keys, so the proof permits arbitrary checksum values.
-/

def words (size : Nat) : List Nat → Bytes
  | [] => []
  | n :: ns => word size n ++ words size ns

theorem words_length (size ns) : (words size ns).length = size * ns.length := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    rw [words, List.length_append, word_length, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

def Canonical (p : PageNo) : Prop := pageNumber p = p ∧ pageOrder p ≤ 20

theorem Canonical.fits {p : PageNo} (h : Canonical p) : p < Nat.pow 256 8 := by
  let unit := 576460752303423488
  have block : unit * Nat.div p unit ≤ unit * 20 := Nat.mul_le_mul_left unit h.2
  have rem : Nat.mod p unit < unit := nat_mod_lt p (by decide)
  have fit := nat_add_lt_add_of_le_of_lt block rem
  rw [nat_div_add_mod] at fit
  exact Nat.lt_trans fit (by decide)

theorem read_children {ps : List PageNo} {raw : Bytes} {pos : Nat}
    (canon : ∀ p, p ∈ ps → Canonical p) (stored : At raw pos (words 8 ps)) :
    readChildren raw ps.length pos = some ps := by
  induction ps generalizing pos with
  | nil => rfl
  | cons p ps ih =>
    rw [words] at stored
    have tail := stored.right
    rw [word_length] at tail
    have one := canon p (.head _)
    have rest := ih (fun q m => canon q (.tail p m)) tail
    change (match readWord raw pos 8, readChildren raw ps.length (pos + 8) with
      | some v, some others => some (pageNumber v :: others)
      | _, _ => none) = _
    rw [stored.left.word_read one.fits, rest]
    dsimp only
    rw [one.1]

def tablePos (n : Nat) := 8 + 16 * (n + 1) + 8 * (n + 1)

def branch (fmt : Layout) (flag : UInt8) (pad : Bytes) (sums : List Nat)
    (ps : List PageNo) (ks : List Bytes) : Bytes :=
  let start := tablePos ks.length + offsets fmt.keyWidth ks.length
  header 2 flag ks.length ++ (pad ++ (words 16 sums ++ (words 8 ps ++
    (table fmt.keyWidth start ks ++ data ks))))

theorem table_pos (n : Nat) : tablePos n = 8 + 24 * (n + 1) := by
  rw [tablePos, Nat.add_assoc, ← Nat.add_mul]

theorem branch_size {pad : Bytes} {sums : List Nat} {ps : List PageNo} {ks : List Bytes}
    (fmt : Layout) (flag : UInt8) (reserved : pad.length = 4)
    (count : ps.length = ks.length + 1) (checks : sums.length = ps.length) :
    (branch fmt flag pad sums ps ks).length =
      branchBytes fmt ks.length (ks.foldr (fun k n => k.length + n) 0) := by
  dsimp only [branch]
  rw [List.length_append, header_length, List.length_append, reserved,
    List.length_append, List.length_append, List.length_append, words_length,
    words_length, table_length, data_length, checks, count, branchBytes,
    ← table_pos, tablePos, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc,
    ← Nat.add_assoc]

private theorem join_branch {raw : Bytes} {fmt : Layout} {n finish : Nat}
    {ps : List PageNo} {ks : List Bytes} (kind : readWord raw 0 1 = some 2)
    (size : readWord raw 2 2 = some n)
    (childRead : readChildren raw (n + 1) (8 + 16 * (n + 1)) = some ps)
    (keyRead : readColumn raw fmt.keyWidth n (tablePos n)
      (tablePos n + offsets fmt.keyWidth n) = some (ks, finish)) :
    decodePage fmt raw = some (.branch ps ks) := by
  rw [decodePage, kind, size]
  change (match readChildren raw (n + 1) (8 + 16 * (n + 1)),
      readColumn raw fmt.keyWidth n (tablePos n) (tablePos n + offsets fmt.keyWidth n) with
    | some children, some (keys, _) => some (Page.branch children keys)
    | _, _ => none) = _
  rw [childRead, keyRead]

theorem read_branch {fmt : Layout} {pad : Bytes} {sums : List Nat} {ps : List PageNo}
    {ks : List Bytes} (flag : UInt8) (tail : Bytes) (reserved : pad.length = 4)
    (checks : sums.length = ps.length) (count : ks.length ≤ 65535)
    (children : ps.length = ks.length + 1) (canon : ∀ p, p ∈ ps → Canonical p)
    (widths : ∀ k, k ∈ ks → widthOk fmt.keyWidth k)
    (limit : Fits fmt.keyWidth (branchBytes fmt ks.length (data ks).length)) :
    decodePage fmt (branch fmt flag pad sums ps ks ++ tail) = some (.branch ps ks) := by
  let fields := At.beginning (branch fmt flag pad sums ps ks) tail
  dsimp only [branch] at fields
  let ⟨kind, size⟩ := read_header (by decide) count fields.left
  have pages := fields.right.right.right
  rw [header_length, reserved, words_length, checks, children] at pages
  have keys := pages.right
  rw [words_length, children] at keys
  have bytes := keys.right
  rw [table_length] at bytes
  have read := read_children canon pages.left
  rw [children] at read
  rw [branchBytes, ← table_pos] at limit
  exact join_branch kind size read
    (read_column widths (fun _ => keys.left) bytes limit)

end Anneal.Redb.Encode
