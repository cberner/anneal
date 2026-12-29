-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PaymentHistory

namespace Update.Machine.Payment
open Spec Dispatch TreeFlow PageLog

variable {σ τ : Type} {db : Direct.Backend τ} {c : Config} {q : Schedule}
    {h : History τ} {a : Adapter σ τ} {e : Engine σ} {pos : σ → Nat}
    {x z : σ} {d : Nat} {path : List (σ × σ)} {i j : Nat}

-- The start index suffices to select the right slice of the schedule.
-- Do not compare requests by their effect. Two identical writes may
-- belong to different calls.
private def Due (q : Schedule) (i j : Nat) (rs : List Request) :=
  j ≤ q.requests.length ∧ batch q i j = rs

private theorem timedAt {start rs}
    (ok : window q start (List.length rs) i j)
    (part : batch q start (start + rs.length) = rs) : Due q i j rs := by
  simp only [window, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, decide_eq_true_eq] at ok
  refine ⟨ok.2, ?_⟩
  rw [ok.1.1]
  cases ok.1.2 with
  | inl empty =>
    rw [List.length_eq_zero_iff.mp empty]
    simp only [batch, List.length_nil, Nat.add_zero, Nat.sub_self, List.take_zero]
  | inr eq => rw [eq]; exact part

private theorem zero (ok : window q 0 0 i j) : Due q i j [] :=
  timedAt ok rfl

private theorem below (ok : window q 0 q.subtree.length i j) :
    Due q i j q.subtree := by
  apply timedAt ok
  simp only [batch, pending, Schedule.requests, List.drop_zero, Nat.zero_add,
    Nat.sub_zero, List.take_left]

private theorem above (ok : window q q.subtree.length q.root.length i j) :
    Due q i j q.root := by
  apply timedAt ok
  simp only [batch, pending, Schedule.requests, List.drop_left, Nat.add_sub_cancel_left,
    List.take_length]

theorem expected {op} (ok : timed q op i j) :
    j ≤ q.requests.length ∧ batch q i j = q.due op := by
  cases op with
  | call id xs dst pc =>
    unfold timed at ok
    unfold Schedule.due
    dsimp only at ok ⊢
    split
    · rename_i pos
      rw [ite_eq_left pos] at ok
      exact below ok
    · rename_i neg
      rw [ite_eq_right neg] at ok
      split
      · rename_i pos
        rw [ite_eq_left pos] at ok
        exact above ok
      · rename_i miss
        rw [ite_eq_right miss] at ok
        exact zero ok
  | finish => exact above ok
  | jump | check | drop | done => exact zero ok

-- Concatenating adjacent batches exactly recovers the entire callback.
private theorem segment (actual : h.Valid db) (seen : h.accepts db c q)
    (tracker : Tracks a q h pos)
    (span : Segment e a.service d x z path)
    (orderedSteps : path.all (ordered pos) = true)
    (limit : pos z ≤ q.requests.length) :
    pos x ≤ pos z ∧ Pays a db c path ∧
      path.flatMap a.published ++ pending q (pos z) = pending q (pos x) := by
  have paid : ∀ u v, pos u ≤ pos v → pos v ≤ q.requests.length →
      Direct.Run db c (a.state u) (a.published (u, v)) (a.state v) := by
    intro u v up cap
    rw [tracker.1, tracker.1, tracker.2]
    exact batchRun actual seen up cap
  induction span with
  | @stop x y _ _ =>
    have up : pos x ≤ pos y := by
      simp only [List.all_cons, List.all_nil, Bool.and_true, ordered,
        decide_eq_true_eq] at orderedSteps
      exact orderedSteps
    refine ⟨up, ?_, ?_⟩
    · intro t ht
      cases List.mem_singleton.mp ht
      exact paid _ _ up limit
    · rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, tracker.2]
      exact rest q up
  | @more x y z path _ _ _ ih =>
    obtain ⟨before, later⟩ := Bool.and_eq_true _ _ |>.mp orderedSteps
    have up : pos x ≤ pos y := of_decide_eq_true before
    obtain ⟨after, pays, total⟩ := ih later limit
    refine ⟨Nat.le_trans up after, ?_, ?_⟩
    · intro t member
      cases member with
      | head => exact paid _ _ up (Nat.le_trans after limit)
      | tail _ ht => exact pays t ht
    · rw [List.flatMap_cons, List.append_assoc, total, tracker.2]
      exact rest q up

private theorem cancel {xs ys zs : List Request}
    (eq : xs ++ zs = ys ++ zs) : xs = ys := by
  have count := congrArg List.length eq
  rw [List.length_append, List.length_append] at count
  have size := Nat.add_right_cancel count
  have first := congrArg (List.take xs.length) eq
  rw [List.take_left, size, List.take_left] at first
  exact first

theorem verified : Law := by
  intro σ τ e a db c q h pos actual seen tracker op x z y path span ok
  simp only [covers, Bool.and_eq_true, Nat.beq_eq] at ok
  obtain ⟨limit, charge⟩ := expected ok.2
  obtain ⟨up, paid, total⟩ := segment actual seen tracker span ok.1.2 limit
  have split := rest q up
  rw [charge] at split
  refine ⟨?_, paid, cancel (total.trans split.symm), ?_⟩
  · rw [tracker.1, tracker.1, ok.1.1]
  · rw [← ok.1.1]; exact split.symm

end Update.Machine.Payment
