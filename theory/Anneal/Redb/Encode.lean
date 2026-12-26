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
public import Anneal.InitLemmas

@[expose] public section

namespace Anneal.Redb.Encode

open Anneal.InitLemmas

/-!
Serialization for redb c64caaa41b960e0daa5bb3e06e91f88387c39dda.
A column stores its bytes in a separate section from its length table.
For variable widths, each four-byte entry records the absolute end of
the field. For fixed widths, no length table is written. The proofs allow
empty fields, repeated offsets and arbitrary unused bytes after the data.
-/

/-- An exact byte sequence at the given offset. -/
def At (raw : Bytes) (pos : Nat) (xs : Bytes) : Prop :=
  ∃ before after, before.length = pos ∧ raw = before ++ (xs ++ after)

variable {raw xs ys : Bytes} {pos : Nat}

theorem At.beginning (xs tail : Bytes) : At (xs ++ tail) 0 xs :=
  ⟨[], tail, rfl, rfl⟩

theorem At.left (h : At raw pos (xs ++ ys)) : At raw pos xs := by
  let ⟨pre, post, len, eq⟩ := h
  exact ⟨pre, ys ++ post, len, by rw [eq, List.append_assoc xs]⟩

theorem At.right (h : At raw pos (xs ++ ys)) : At raw (pos + xs.length) ys := by
  let ⟨pre, post, len, eq⟩ := h
  exact ⟨pre ++ xs, post, by rw [List.length_append, len],
    by rw [eq, List.append_assoc pre, List.append_assoc xs]⟩

theorem At.bound (h : At raw pos xs) : pos + xs.length ≤ raw.length := by
  let ⟨pre, post, len, eq⟩ := h
  rw [eq, List.length_append, List.length_append, len]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

private theorem skip (pre tail : Bytes) : (pre ++ tail).drop pre.length = tail := by
  induction pre with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem cut (pre tail : Bytes) : (pre ++ tail).take pre.length = pre := by
  induction pre with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

theorem At.slice (h : At raw pos xs) : (raw.drop pos).take xs.length = xs := by
  let ⟨pre, post, len, eq⟩ := h
  rw [eq, ← len, skip, cut]

def word : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, v => UInt8.ofNat (Nat.mod v 256) :: word n (Nat.div v 256)

theorem word_length (n v : Nat) : (word n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (Nat.div v 256))

private theorem word_value {n v : Nat} (fit : v < Nat.pow 256 n) :
    (word n v).foldr (fun b a => b.toNat + 256 * a) 0 = v := by
  induction n generalizing v with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fit)).symm
  | succ n ih =>
    have small : Nat.mod v 256 < Nat.pow 2 8 := nat_mod_lt v (by decide)
    rw [nat_pow_succ, Nat.mul_comm] at fit
    rw [word, List.foldr_cons, u8_toNat_ofNat_of_lt small,
      ih (nat_div_lt_of_lt_mul fit), Nat.add_comm, nat_div_add_mod]

theorem At.word_read {n v : Nat} (atWord : At raw pos (word n v))
    (fit : v < Nat.pow 256 n) : readWord raw pos n = some v := by
  have bound := atWord.bound
  have slice := atWord.slice
  rw [word_length] at bound slice
  rw [readWord, ite_eq_left bound, slice, word_value fit]

/-- Serialized fields, in declaration order. -/
def data : List Bytes → Bytes
  | [] => []
  | x :: rest => x ++ data rest

/-- Entries for the variable-width column starting at `pos`. -/
def ends : Nat → List Bytes → Bytes
  | _, [] => []
  | pos, x :: rest => word 4 (pos + x.length) ++ ends (pos + x.length) rest

def table (width : Option Nat) (pos : Nat) (cells : List Bytes) : Bytes :=
  match width with
  | none => ends pos cells
  | some _ => []

private theorem ends_length (pos : Nat) (cells : List Bytes) :
    (ends pos cells).length = 4 * cells.length := by
  induction cells generalizing pos with
  | nil => rfl
  | cons x xs ih =>
    rw [ends, List.length_append, word_length, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem table_length (w pos cells) :
    (table w pos cells).length = offsets w cells.length := by
  cases w with
  | none => exact ends_length _ _
  | some _ => rfl

theorem data_length (cells : List Bytes) :
    (data cells).length = cells.foldr (fun k n => k.length + n) 0 := by
  induction cells with
  | nil => rfl
  | cons x xs ih => rw [data, List.length_append, ih, List.foldr_cons]

/-- Fixed columns need no table and therefore no 32-bit end bound. -/
def Fits (w : Option Nat) (last : Nat) : Prop :=
  w = none → last < 4294967296

def HasTable (raw : Bytes) (w : Option Nat) (addr start : Nat) (xs : List Bytes) : Prop :=
  w = none → At raw addr (table w start xs)

private def nextEnd (raw : Bytes) (w : Option Nat) (addr start : Nat) : Option Nat :=
  match w with
  | some n => some (start + n)
  | none => readWord raw addr 4

private theorem one_end {w : Option Nat} {addr start : Nat} {x : Bytes}
    {rest : List Bytes} (layout : widthOk w x)
    (indices : HasTable raw w addr start (x :: rest)) (fit : Fits w (start + x.length)) :
    nextEnd raw w addr start = some (start + x.length) := by
  cases w with
  | some n =>
    have eq : x.length = n := layout
    rw [eq]; rfl
  | none =>
    have idx := indices rfl
    change At _ _ (word 4 _ ++ _) at idx
    exact idx.left.word_read (fit rfl)

/-- Inverse for the separated table and field data at any addresses. -/
theorem read_column {w : Option Nat} {addr start : Nat} {cells : List Bytes}
    (layout : ∀ x, x ∈ cells → widthOk w x) (indices : HasTable raw w addr start cells)
    (payload : At raw start (data cells)) (fit : Fits w (start + (data cells).length)) :
    readColumn raw w cells.length addr start = some (cells, start + (data cells).length) := by
  induction cells generalizing addr start with
  | nil => rfl
  | cons x rest ih =>
    rw [data, List.length_append, ← Nat.add_assoc] at fit
    rw [data] at payload
    have step := one_end (layout x (.head _)) indices
      (fun h => Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (fit h))
    have indexRest : HasTable raw w (addr + 4) (start + x.length) rest := by
      intro h
      subst w
      have idx := indices rfl
      change At _ _ (word 4 _ ++ _) at idx
      have skipped := idx.right
      rw [word_length] at skipped
      exact skipped
    have tail := ih (fun y hy => layout y (.tail x hy)) indexRest payload.right fit
    change (match nextEnd raw w addr start with
      | none => none
      | some b => if start ≤ b ∧ b ≤ raw.length then
          match readColumn raw w rest.length (addr + 4) b with
          | none => none
          | some (rs, finish) =>
            some (((raw.drop start).take (b - start)) :: rs, finish)
        else none) = _
    rw [step]
    dsimp only
    rw [ite_eq_left (And.intro (Nat.le_add_right _ _) payload.left.bound), tail]
    dsimp only
    rw [nat_add_sub_cancel_left, payload.left.slice, data, List.length_append, Nat.add_assoc]

end Anneal.Redb.Encode
