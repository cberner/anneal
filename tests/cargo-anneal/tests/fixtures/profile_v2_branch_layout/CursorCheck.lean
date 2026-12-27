-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EraseMir
import Trusted.MirSemantics.Boundary

namespace CursorCheck
open Trusted.MirAst Trusted.MirSemantics EraseMir

-- A body can have hundreds of locals, including slice iterators. Check
-- the uses in short groups and keep the original local indices.
theorem split {b : Body} {i j : Nat} {ts : List MirTy} (k : Nat)
    (length : i + (ts.take k).length = j)
    (first : iteratorUsesValidFromV2 b i (ts.take k) = true)
    (rest : iteratorUsesValidFromV2 b j (ts.drop k) = true) :
    iteratorUsesValidFromV2 b i ts = true := by
  induction ts generalizing i k with
  | nil => rfl
  | cons t ts ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.length_nil, Nat.add_zero] at length
      subst j
      exact rest
    | succ k =>
      rw [List.take_succ_cons, List.length_cons, Nat.add_succ,
        ← Nat.succ_add] at length
      rw [List.take_succ_cons, iteratorUsesValidFromV2] at first
      rw [iteratorUsesValidFromV2]
      rw [Bool.and_eq_true] at first ⊢
      exact ⟨first.1, ih k length first.2 rest⟩

private theorem group0 :
    iteratorUsesValidFromV2 body_13 0 (body_13.locals.take 96) = true := by
  decide

private theorem group96 :
    iteratorUsesValidFromV2 body_13 96 ((body_13.locals.drop 96).take 33) = true := by
  decide

private theorem group129 :
    iteratorUsesValidFromV2 body_13 129 ((body_13.locals.drop 129).take 38) = true := by
  decide

private theorem group167 :
    iteratorUsesValidFromV2 body_13 167 ((body_13.locals.drop 167).take 21) = true := by
  decide

private theorem group188 :
    iteratorUsesValidFromV2 body_13 188 ((body_13.locals.drop 188).take 22) = true := by
  decide

private theorem group210 :
    iteratorUsesValidFromV2 body_13 210 (body_13.locals.drop 210) = true := by
  decide

theorem valid13 : bodyIteratorUsesValidV2 body_13 = true := by
  unfold bodyIteratorUsesValidV2
  refine split (j := 96) 96 rfl group0 ?_
  refine split (j := 129) 33 rfl group96 ?_
  refine split (j := 167) 38 rfl group129 ?_
  refine split (j := 188) 21 rfl group167 ?_
  refine split (j := 210) 22 rfl group188 ?_
  exact group210

end CursorCheck
