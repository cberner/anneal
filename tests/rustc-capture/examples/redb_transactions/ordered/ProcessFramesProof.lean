-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProcessLoop
import ProcessLinesProof

namespace MVCC.ProcessFrames
open TypedCalls MirEvidenceUnpersistedMir ProcessLines

theorem available (rs) :
    ∃ t, Uses body_process (path rs) t ∧ t.events = head ++ turns rs := by
  obtain ⟨t, steps, log⟩ := loop rs (enter (path rs))
  exact ⟨t, (TypedSteps.iffUses _ _ t).mp ((TypedSteps.count _ _ 9).trans steps), log⟩

theorem reduce (out : SweepPlan.Output) (ids : List Nat) (rs) :
    MirView.fold step (.ready rs ids out) ((turns rs).filter relevant) =
      some (.ready [] (ids ++ (batch rs).ids) (append out (result out.state rs))) := by
  induction rs generalizing out ids with
  | nil =>
    change some (Cursor.ready [] ids out) =
      some (.ready [] (ids ++ []) ⟨out.released ++ [], out.kept ++ [], out.state⟩)
    rw [List.append_nil, List.append_nil, List.append_nil]
  | cons r rs ih =>
    obtain ⟨id, ps⟩ := r
    let a := collect out.state ps
    let b : SweepPlan.Output := ⟨out.released ++ a.freed, out.kept ++ [a.kept], a.state⟩
    rw [turns, List.filter_append]
    change MirView.fold step (.ready rs (ids ++ [id]) b) ((turns rs).filter relevant) = _
    rw [ih]
    simp only [batch, result, append, b, a, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append]

theorem range (lo hi) : Runs body_rangeData (rangePath lo hi) := by
  unfold rangePath
  cases decide (hi ≤ lo) <;> exact records Links.law.allUnpersistedMir.link_rangeData rfl

theorem stack (s lo hi rs) : ∃ a, Bound s lo hi rs a := by
  obtain ⟨t, run, _⟩ := available rs
  obtain ⟨u, read⟩ := (range lo hi).1
  obtain ⟨v, calls⟩ := (lines s rs).1
  exact ⟨⟨t, u, v⟩, run, read, calls⟩

theorem seen {s lo hi rs a} (h : Bound s lo hi rs a) : Seen s lo hi rs a := by
  obtain ⟨u, ran, log⟩ := available rs
  have eq : a.process = u := (TypedSteps.law body_process).2 _ |>.2 _ _ h.process ran
  rw [← eq] at log
  have done : MirView.fold step (start s rs) (a.process.events.filter relevant) =
      some (finish s rs) := by
    rw [log, List.filter_append]
    exact reduce ⟨[], [], s⟩ [] rs
  exact ⟨log, (range lo hi).2 _ h.range, (lines s rs).2 _ h.lines, done, effect (fun _ => rfl) done⟩

theorem empty {lo hi} (data) (le : hi ≤ lo) : selected lo hi data = [] := by
  induction data with
  | nil => rfl
  | cons row rs ih =>
    rw [selected, ite_eq_right, ih]
    intro h
    exact Nat.not_lt_of_ge (Nat.le_trans le (of_decide_eq_true h.2)) h.1

theorem law : Law :=
  fun s lo hi data => ⟨empty data, stack s lo hi _, fun _ => seen⟩

end MVCC.ProcessFrames
