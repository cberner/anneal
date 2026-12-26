-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeEffect
import FlowFields

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

variable {d : Directory} {c : Config} {rs qs : List Request}

theorem preparedAppend (first : Prepared c d rs) (next : Prepared c (final d rs) qs) :
    Prepared c d (rs ++ qs) := by
  induction rs generalizing d with
  | nil => exact next
  | cons r tail ih => exact ⟨first.1, ih first.2 next⟩

theorem finalAppend (d : Directory) (rs qs : List Request) :
    final d (rs ++ qs) = final (final d rs) qs := by
  induction rs generalizing d with
  | nil => rfl
  | cons r tail ih => exact ih _

private theorem unchanged {ps : List Page} {i : Nat} (hi : i < ps.length) :
    ps.set i ps[i] = ps := by
  induction ps generalizing i with
  | nil => exact nomatch hi
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (p :: ·) (ih (Nat.lt_of_succ_lt_succ hi))

theorem currentChild {ps : List Page} {ks : List Bytes} {s : Store} {p q : Page}
    {i : Nat} (base : Present c s d) (entry : d p = some (.branch ps ks))
    (pos : ps[i]? = some q) : i < ps.length ∧ q.valid ∧ ps.set i q = ps := by
  let ⟨bound, same⟩ := List.getElem?_eq_some_iff.mp pos
  subst q
  exact ⟨bound, (base _ _ entry).1 _ (List.getElem_mem _), unchanged bound⟩

end TreeFlow
