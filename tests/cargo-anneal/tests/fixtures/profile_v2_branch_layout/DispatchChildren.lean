-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchBranchSpec

namespace Dispatch
open Spec BranchBuild

theorem nodeLen (sums : Checksums) (ps : List Page) (i : Nat) :
    (children sums i ps).length = ps.length := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih => simp only [children, List.length_cons, ih]

theorem nodeAt (sums : Checksums) (ps : List Page) (i j : Nat)
    (hj : j < ps.length) :
    (children sums i ps)[j]? = some (child ps[j] (sums (i + j))) := by
  induction ps generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ hj)
  | cons p ps ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hj' : j < ps.length := Nat.lt_of_succ_lt_succ hj
      change (children sums (i + 1) ps)[j]? =
        some (child ps[j] (sums (i + (j + 1))))
      rw [ih (i + 1) j (Nat.lt_of_succ_lt_succ hj), Nat.add_right_comm i 1 j,
        Nat.add_assoc]

namespace BranchArgs

theorem sizes (a : BranchArgs) :
    a.nodes.length = a.ps.length ∧ a.keys.length = a.ks.length :=
  ⟨nodeLen _ _ _, List.length_map _⟩

theorem page (a : BranchArgs) (i : Nat) (h : i < a.ps.length) :
    a.nodes[i]? = some (child a.ps[i] (a.sums i)) ∧
    a.pointer i = number a.ps[i] := by
  have get := nodeAt a.sums a.ps 0 i h
  rw [Nat.zero_add] at get
  exact ⟨get, by rw [pointer, List.getElem?_eq_getElem h]⟩

theorem bytes (a : BranchArgs) (i : Nat) (h : i < a.ks.length) :
    a.keys[i]? = some (.bytes a.ks[i]) ∧ a.key i = .bytes a.ks[i] := by
  simp only [keys, key, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, and_self]

end BranchArgs
end Dispatch
