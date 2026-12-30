-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ResumeSpec
import GapCalls
import Map
import Tree

namespace InsertRun.Resume
open Spec TreeEdit

variable {c : Config} {order : Compare} {g : Flush.Gap}
  {xs ys : List Entry} {e : Entry}

theorem rows (d : Bool) (gap : Flush.Gap) :
    gap.result = (live d gap).rows := by
  cases d <;> simp [Flush.Gap.result, Flush.Gap.buffer, State.rows, State.before,
    State.after, live, List.append_assoc]

-- The first pending row follows the gap in a descending run.
private theorem before (ord : KeyOrder c order)
    (asc : ordered c (xs ++ e :: ys)) :
    Scan.Cut order (.before e.1) xs (e :: ys) := by
  constructor
  · intro x m
    rw [earlier, (ord.less _ _).mpr (MapProof.across asc m (.head _))]
  · intro y m
    cases m with
    | head => rw [earlier, (ord.equal _ _).mpr rfl]
    | tail _ h =>
      have sorted : ordered c (e :: ys) :=
        List.Pairwise.sublist (List.sublist_append_right _ _) asc
      rw [earlier, (ord.greater _ _).mpr ((List.pairwise_cons.mp sorted).1 y h)]

-- The last pending row precedes the gap in an ascending run.
private theorem afterKey (ord : KeyOrder c order)
    (asc : ordered c (xs ++ ys)) (last : xs.getLast? = some e) :
    Scan.Cut order (.afterKey e.1) xs ys := by
  constructor
  · intro x m
    have sorted : ordered c xs :=
      List.Pairwise.sublist (List.sublist_append_left _ _) asc
    cases Tree.through_last ord.trans sorted last (.inl rfl) x m with
    | inl eq => rw [earlier, (ord.equal _ _).mpr eq]
    | inr lt => rw [earlier, (ord.less _ _).mpr lt]
  · intro y m
    have lt := MapProof.across asc (List.mem_of_getLast? last) m
    rw [earlier, (ord.greater _ _).mpr lt]

private theorem legal (ok : TreeFlow.Grow.Key c e.1) :
    Scan.Legal c (.included e.1) :=
  ⟨Nat.lt_of_le_of_lt ok.2 (by decide), ok.1⟩

theorem choose (tb d : Bool) {fixed : Bool} (ord : KeyOrder c (cmp fixed))
    (asc : ordered c g.result) (has : g.run ≠ [])
    (keys : ∀ x, x ∈ g.run → TreeFlow.Grow.Key c x.1) :
    let s := live d g
    ∃ q, target (program tb) s.repr = some q ∧ Scan.LegalGap c q ∧
      Scan.Cut (cmp fixed) q s.before s.after := by
  let s := live d g
  have sorted : ordered c (live d g).rows := by rw [← rows]; exact asc
  have peek := (peeks tb s).2.1
  change ∃ q, target (program tb) s.repr = some q ∧ _
  unfold target
  rw [peek]
  cases d with
  | false =>
    have endRun := List.getLast?_eq_some_getLast has
    have last : s.before.getLast? = some (g.run.getLast has) := by
      change (g.earlier ++ (g.left ++ g.run)).getLast? = _
      rw [List.getLast?_append, List.getLast?_append, endRun]
      rfl
    refine ⟨.afterKey (g.run.getLast has).1, ?_,
      legal (keys _ (List.mem_of_getLast? endRun)), afterKey ord sorted last⟩
    unfold State.repr
    rw [last]
    rfl
  | true =>
    cases eq : g.run with
    | nil => exact False.elim (has eq)
    | cons x rest =>
      refine ⟨.before x.1, ?_, legal (keys x (eq ▸ List.Mem.head _)), ?_⟩
      · have buf : s.buffer = x :: rest := eq
        rw [buf]
        rfl
      · change Scan.Cut _ _ (g.earlier ++ g.left) (g.run ++ (g.right ++ g.later))
        change ordered c ((g.earlier ++ g.left) ++ (g.run ++ (g.right ++ g.later))) at sorted
        rw [eq] at sorted ⊢
        exact before ord sorted

end InsertRun.Resume
