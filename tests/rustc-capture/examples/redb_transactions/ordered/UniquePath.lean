-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedPath

namespace MVCC.TypedPath
open MirView ControllerPath

variable {M : Type} {m : Machine M} {pc : Nat} {x y z : M} {ss : List Statement}

theorem sameLocals (single : Deterministic m) (left : Statements m pc x ss y)
    (right : Statements m pc x ss z) : y = z := by
  induction left generalizing z with
  | nil => cases right; rfl
  | cons first rest ih =>
    cases right with
    | cons other tail =>
      have eq := single _ _ _ _ _ first other
      cases eq
      exact ih tail

theorem sameSuccessor {edge a b p q} (left : Successor m x edge a p)
    (right : Successor m x edge b q) : a = b ∧ p = q := by
  cases left with
  | branch read =>
    cases right with
    | branch other =>
      cases Option.some.inj (read.symm.trans other)
      exact ⟨rfl, rfl⟩
  | _ => cases right; exact ⟨rfl, rfl⟩

theorem samePath {b next l r} (single : Deterministic m)
    (left : Run b m next x l y) (right : Run b m next x r z) :
    l = r ∧ y = z := by
  induction left generalizing r z with
  | endAt => cases right; exact ⟨rfl, rfl⟩
  | block atPc body go edge tail ih =>
    cases right with
    | block second statements branch step rest =>
      cases Option.some.inj (second.symm.trans atPc)
      cases sameLocals single body statements
      obtain ⟨rfl, rfl⟩ := sameSuccessor go branch
      cases single _ _ _ _ _ edge step
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

end MVCC.TypedPath
