-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateBuild
import Map

namespace Update
open Spec

variable {c : Config} {cmp : Compare} {s db : Store} {h level : Nat}
  {t root : Option View} {q : Bytes} {value : Option Bytes}

theorem builds (order : Spec.Transitive c) (s : Store)
    (tree : Valid c db level root) :
    Rebuild c s db level (rows root) root.toList := by
  cases root with
  | none =>
    have height : level = 0 := tree
    subst level
    exact vacant _ _ _
  | some v =>
    rw [singleton]
    exact rebuild order s tree

private theorem decoded (order : KeyOrder c cmp)
    (tree : Valid c db level root) (x : Bytes) :
    readKey c db cmp (level + 1) (root.map View.root) x =
      some (lookup x (rows root)) := by
  cases root with
  | none => rfl
  | some v =>
    rw [singleton]
    exact (MapProof.access_law _ _ order _ _ v tree).1 x

-- First recover the actual walk. The existing map proof identifies
-- its output as edit, so a byte-level conservation equation suffices
-- to put the same row sequence in both Walk and Rebuild.
theorem change (order : KeyOrder c cmp)
    (pre : Valid c s h t) (post : Valid c db level root)
    (out : rows root = edit cmp q value (rows t)) :
    Change c cmp s h t q value (lookup q (rows t)) db level root := by
  have writes := builds order.trans s post
  have law :
      Search c cmp s h q value (lookup q (rows t)) (rows root) t ∧
      (rows root).length + (lookup q (rows t)).toList.length =
        (rows t).length + value.toList.length ∧
      ∀ x, lookup x (rows root) =
        if x = q then value else lookup x (rows t) := by
    cases t with
    | none =>
      rw [out]
      refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
      · cases value <;> rfl
      · intro x
        cases value with
        | none =>
          by_cases eq : x = q
          · rw [ite_eq_left eq]; rfl
          · rw [ite_eq_right eq]; rfl
        | some => rfl
    | some v =>
      have tree : WellFormedTree c s h v := pre
      let ⟨path, prior, ys, walk⟩ :=
        (MapProof.walk_law _ _ order _ _ _ tree q value).1
      have facts := MapProof.walked order walk
      have old : prior = lookup q (rows (some v)) := by
        rw [singleton]
        exact facts.2.2.1
      have same : ys = rows root := by
        rw [out, singleton]
        exact facts.2.2.2
      subst ys
      subst prior
      let ⟨seek, _⟩ := (MapProof.access_law _ _ order _ _ _ tree).2.2.2
        q value path _ _ walk
      refine ⟨⟨path, walk, seek⟩, ?_, ?_⟩
      · have count := (MapProof.root_law _ _ order s).2.2 _ _ tree
          q value path _ _ walk db level root writes
        rw [singleton] at count ⊢
        exact count
      · have point := (MapProof.mutation_law _ _ order _ _ _ tree
          q value path _ _ walk db level root writes).2.2
        intro x
        rw [singleton]
        cases root with
        | none => exact point x
        | some w => rw [singleton]; exact point x
  let ⟨search, count, get⟩ := law
  refine ⟨post, search, writes, rfl, out, count, ?_, ?_, ?_⟩
  · rw [get, ite_eq_left rfl]
  · intro x ne
    rw [get, ite_eq_right ne]
  · intro x
    rw [decoded order post, get]

end Update
