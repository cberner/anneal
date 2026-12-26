-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorSpec
import Lex
import Tree
import Anneal.Redb.KeyOrder
import Init.Data.List.TakeDrop

namespace Separator

open Spec Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.Redb.KeyOrder (PlainSlice)
open Anneal.InitLemmas

variable {cm : CallerMemory} {p q : PtrVal} {n m : UInt64}
  {xs ys : List UInt8}

theorem Input.plain (h : Input cm p n xs) :
    PlainSlice (entryMemoryWithCaller cm) (p, n) xs :=
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

-- Use one arbitrary variable-width configuration for the bounds. The
-- order, and therefore the cut, is independent of the page geometry.
theorem routes {a b : Bytes} (lt : compareBytes a b = .less) :
    Routes a b (byteSeparator none a b) := by
  let k := byteSeparator none a b
  let ⟨lower, upper, short, _⟩ :=
    ByteKeys.separates ⟨4096, none, none, fun _ _ => False⟩ a b lt
  refine ⟨lower, upper, short, ?_⟩
  intro c l r ks js left right alive low high
  have trans := (ByteKeys.total c).trans
  have cut : divides (byteKeys c) l k r := by
    constructor
    · intro x hx
      cases low x hx with
      | inl eq => rw [eq]; exact lower
      | inr h =>
        cases lower with
        | inl eq =>
          have he : a = k := eq
          right
          rw [← he]
          exact h
        | inr h' => exact .inr (trans _ a _ h h')
    · intro y hy
      cases high y hy with
      | inl eq => rw [← eq]; exact upper
      | inr h => exact trans _ b _ upper h
  exact ⟨cut, ((Tree.branch_laws _ trans).2 l r ks js k left right alive cut).1⟩

abbrev bits (xs : List UInt8) := xs.map UInt8.toBitVec

-- The iterator counts equal references by the byte values they point
-- at. The page model uses equality of the corresponding bit vectors.
theorem prefix_count (xs ys : List UInt8) :
    common (bits xs) (bits ys) = Anneal.Redb.KeyOrder.common xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      change common (x.toBitVec :: bits xs) (y.toBitVec :: bits ys) = _
      rw [common, Anneal.Redb.KeyOrder.common, byteCmp]
      cases Nat.lt_trichotomy x.toNat y.toNat with
      | inl lt =>
        have ne : x.toBitVec ≠ y.toBitVec :=
          fun eq => Nat.ne_of_lt lt (congrArg BitVec.toNat eq)
        rw [ite_eq_right ne, nat_blt_true lt]
        rfl
      | inr h =>
        cases h with
        | inl eq =>
          have same : x.toBitVec = y.toBitVec := BitVec.eq_of_toNat_eq eq
          rw [ite_eq_left same, ih, eq, nat_blt_false (Nat.le_refl _)]
          rfl
        | inr gt =>
          have ne : x.toBitVec ≠ y.toBitVec :=
            fun eq => Nat.ne_of_gt gt (congrArg BitVec.toNat eq)
          rw [ite_eq_right ne, nat_blt_false (Nat.le_of_lt gt), nat_blt_true gt]
          rfl

-- The expected data pointer and metadata after the two strict tests.
-- This uses the count produced by the callback traversal.
noncomputable def select (p : PtrVal) (n : UInt64) (q : PtrVal)
    (m : UInt64) (i : Nat) : Val :=
  if i + 1 < n.toNat ∧ i + 1 < m.toNat then
    .slicePtr q (UInt64.ofNat (i + 1))
  else .slicePtr p n

theorem reads (x : Input cm p n xs) (y : Input cm q m ys) :
    let k := byteSeparator none (bits xs) (bits ys)
    let v := borrow p n q k
    v = select p n q m (Anneal.Redb.KeyOrder.common xs ys) ∧ Reads cm v k := by
  let i := Anneal.Redb.KeyOrder.common xs ys + 1
  have left : (bits xs).length = n.toNat := (List.length_map _).trans x.plain.size.symm
  have right : (bits ys).length = m.toNat := (List.length_map _).trans y.plain.size.symm
  dsimp only [byteSeparator, Option.isSome]
  rw [ite_eq_right (show false ≠ true by intro h; cases h), prefix_count, left, right]
  unfold select
  by_cases cut : i < n.toNat ∧ i < m.toNat
  · rw [ite_eq_left cut, ite_eq_left cut]
    have size : ((bits ys).take i).length = i := by
      rw [List.length_take, right, Nat.min_eq_left (Nat.le_of_lt cut.2)]
    unfold borrow
    rw [size, ite_eq_left cut.1]
    refine ⟨rfl, ?_⟩
    have limit : i ≤ ys.length := Nat.le_trans (Nat.le_of_lt cut.2) (Nat.le_of_eq y.plain.size)
    have fit : (UInt64.ofNat i).toNat = i :=
      toNat_uint64_ofNat_lt (Nat.lt_trans cut.2 m.toBitVec.isLt)
    unfold bits
    rw [← List.map_take]
    refine .slice _ _ _ ?_ ?_
    · rw [fit]
      exact y.plain.read limit
    · rw [fit, List.length_take, Nat.min_eq_left limit]
  · rw [ite_eq_right cut, ite_eq_right cut]
    unfold borrow
    rw [left, ite_eq_right (Nat.lt_irrefl _)]
    refine ⟨rfl, .slice p n xs ?_ x.plain.size.symm⟩
    have h := x.plain.read (Nat.le_refl xs.length)
    rw [List.take_length] at h
    rw [x.2.2.1]
    exact h

end Separator
