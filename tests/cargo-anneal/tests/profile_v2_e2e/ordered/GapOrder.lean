-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GapReject
import Lex
import Map
import Tree

namespace InsertRun
open Spec

variable {c : Config} {order : Compare} {k : Bytes} {s : State}
  {xs ys : List Entry}

-- The live bound may be in a different leaf. Use just its position in
-- the ordered sequence, without assuming it is the last buffered row.
private theorem lower (ord : KeyOrder c order) (asc : ordered c xs) :
    low order k xs.getLast? = false ↔ ∀ x, x ∈ xs → c.lt x.1 k := by
  cases h : xs.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp h
    subst xs
    exact ⟨fun _ _ m => (by cases m), fun _ => rfl⟩
  | some e =>
    have ok : low order k (some e) = false ↔ order k e.1 = .greater := by
      cases v : order k e.1 <;> simp [low, v]
    rw [ok, ord.greater]
    refine ⟨?_, fun all => all e (List.mem_of_getLast? h)⟩
    intro lt x hx
    cases Tree.through_last ord.trans asc h (.inl rfl) x hx with
    | inl same => rw [same]; exact lt
    | inr before => exact ord.trans _ _ _ before lt

private theorem upper (ord : KeyOrder c order) (asc : ordered c ys) :
    high order k ys.head? = false ↔ ∀ y, y ∈ ys → c.lt k y.1 := by
  cases ys with
  | nil => exact ⟨fun _ _ m => (by cases m), fun _ => rfl⟩
  | cons e rest =>
    have ok : high order k (e :: rest).head? = false ↔ order k e.1 = .less := by
      cases v : order k e.1 <;> simp [high, v]
    rw [ok, ord.less]
    refine ⟨?_, fun all => all e (.head _)⟩
    intro lt y hy
    cases hy with
    | head => exact lt
    | tail _ m => exact ord.trans _ _ _ lt ((List.pairwise_cons.mp asc).1 y m)

private theorem sorted (asc : ordered c (xs ++ ys))
    (left : ∀ x, x ∈ xs → c.lt x.1 k) (right : ∀ y, y ∈ ys → c.lt k y.1)
    (v : Bytes) : ordered c (xs ++ (k, v) :: ys) := by
  induction xs with
  | nil => exact List.pairwise_cons.mpr ⟨right, asc⟩
  | cons e rest ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp asc
    refine List.pairwise_cons.mpr ⟨?_, ih tail (fun x h => left x (.tail _ h))⟩
    intro x hx
    cases List.mem_append.mp hx with
    | inl h => exact first x (List.mem_append_left _ h)
    | inr h =>
      cases h with
      | head => exact left e (.head _)
      | tail _ m => exact first x (List.mem_append_right _ m)

private theorem update (ord : KeyOrder c order)
    (left : ∀ x, x ∈ xs → c.lt x.1 k) (v q : Bytes) :
    lookup q (xs ++ (k, v) :: ys) =
      if q = k then some v else lookup q (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨x, w⟩ := e
    have ne : x ≠ k := fun h => MapProof.irrefl ord k (h ▸ left (x, w) (.head _))
    by_cases eq : q = x
    · subst q
      simp [lookup, ne]
    · simp only [List.cons_append, lookup, ite_eq_right eq]
      exact ih (fun a ha => left a (.tail _ ha))

theorem inserted (ord : KeyOrder c order) (asc : ordered c s.rows)
    (ok : Between c s k) (v : Bytes) : Inserted c s (k, v) := by
  have sides :
      (s.push (k, v)).before = (if s.descending then s.before
        else s.before ++ [(k, v)]) ∧
      (s.push (k, v)).after = (if s.descending then (k, v) :: s.after
        else s.after) := by
    cases s with
    | mk d _ _ _ _ => cases d <;>
        simp [State.push, State.before, State.after, List.append_assoc]
  refine ⟨sides.1, sides.2, ?_⟩
  have rows : (s.push (k, v)).rows = s.before ++ (k, v) :: s.after := by
    rw [State.rows, sides.1, sides.2]
    cases s.descending <;> simp [List.append_assoc]
  rw [rows]
  refine ⟨rfl, sorted asc ok.1 ok.2 v, ?_, ?_, update ord ok.1 v⟩
  · simp only [State.rows, List.length_append, List.length_cons, Nat.add_assoc]
  · apply MapProof.lookup_miss
    intro w hw
    cases List.mem_append.mp hw with
    | inl h => exact MapProof.irrefl ord k (ok.1 _ h)
    | inr h => exact MapProof.irrefl ord k (ok.2 _ h)

private theorem unique {tb fixed k b} (h : Rejects (program tb) fixed s k b) :
    ∀ out, Rejects (program tb) fixed s k out ↔ out = b := by
  intro out
  unfold Rejects at *
  rw [h]
  cases b <;> cases out <;> simp [flag]

theorem law : Law := by
  refine ⟨code, ByteKeys.byte_law, WordOrder.total, peeks, ?_⟩
  intro tb fixed c ord s asc types k hk
  have both : (low (cmp fixed) k s.before.getLast? ||
      high (cmp fixed) k s.after.head?) = false ↔ Between c s k := by
    rw [Bool.or_eq_false_iff,
      lower ord (List.Pairwise.sublist (List.sublist_append_left _ _) asc),
      upper ord (List.Pairwise.sublist (List.sublist_append_right _ _) asc)]
    rfl
  refine ⟨_, unique (rejects tb fixed s k hk types), both, ?_,
    fun accepted => inserted ord asc (both.mp accepted)⟩
  intro found
  cases h : low (cmp fixed) k s.before.getLast? || high (cmp fixed) k s.after.head? with
  | true => rfl
  | false => exact False.elim (found (inserted ord asc (both.mp h) []).2.2.2.2.2.1)

end InsertRun
