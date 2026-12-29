-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateSpec
import Tree

namespace Update
open Spec

variable {c : Config} {cmp : Compare} {s db : Store} {h level : Nat}
  {t root : Option View} {q v w : Bytes} {prior : Option Bytes}

-- A client learns that replacement preserves the count even if it
-- rewrites an internal path or raises the root.
theorem replace (ok : Change c cmp s h t q (some v) prior db level root)
    (found : lookup q (rows t) = some w) :
    prior = some w ∧ (rows root).length = (rows t).length ∧
      readKey c db cmp (level + 1) (root.map View.root) q = some (some v) := by
  have saved := ok.old.symm.trans found
  subst prior
  refine ⟨rfl, Nat.add_right_cancel ok.length, ?_⟩
  rw [ok.read, ite_eq_left rfl]

theorem last (ok : Change c cmp s h t q none prior db level root)
    (one : rows t = [(q, w)]) :
    prior = some w ∧ root = none := by
  have found : lookup q (rows t) = some w := by
    rw [one, lookup, ite_eq_left rfl]
  have saved := ok.old.symm.trans found
  subst prior
  have count := ok.length
  rw [one] at count
  have zero : (rows root).length = 0 := Nat.succ.inj count
  refine ⟨rfl, ?_⟩
  cases root with
  | none => rfl
  | some v =>
    have empty := List.eq_nil_of_length_eq_zero zero
    unfold rows contents at empty
    change v.rows ++ [] = [] at empty
    rw [List.append_nil] at empty
    have tree : WellFormedTree c db level v := ok.valid
    exact False.elim ((Tree.tree_laws _ _ _ _ tree).1 empty)

end Update
