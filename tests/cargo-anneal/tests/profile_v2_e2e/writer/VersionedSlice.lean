-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalBytes
import PaymentSegment
import VersionedSpec

namespace Update.Descent.Versioned
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Public Machine.Caller
open Machine.Payment (History ordered charges)
open Machine.Publications (Arrived Complete writes)
open Physical (Matches)

variable {σ τ : Type}

open Machine.Payment

variable {c : Config} {q : Schedule} {h : History τ} {db : Direct.Backend τ}
    {read : Nat → Store} {rs : List Request}
    {ws : List (Page × Option Bytes)} {i j : Nat}

private theorem consume (ok : check c read i rs ws = true) (n : Nat)
    (bound : n ≤ rs.length) :
    check c read (i + n) (rs.drop n) (ws.drop n) = true := by
  induction n generalizing i rs ws with
  | zero => exact ok
  | succ n ih =>
    cases rs with
    | nil => cases bound
    | cons r rs =>
      cases ws with
      | nil => cases ok
      | cons w ws =>
        obtain ⟨p, out⟩ := w
        simp only [check, Bool.and_eq_true] at ok
        rw [← Nat.add_assoc, Nat.add_right_comm i n 1]
        exact ih ok.2 (Nat.le_of_succ_le_succ bound)

private theorem prefixOnly (ok : check c read i rs ws = true) (n : Nat) :
    check c read i (rs.take n) (ws.take n) = true := by
  induction n generalizing i rs ws with
  | zero => rfl
  | succ n ih =>
    cases rs with
    | nil =>
      cases ws with
      | nil => rfl
      | cons => cases ok
    | cons r rs =>
      cases ws with
      | nil => cases ok
      | cons w ws =>
        obtain ⟨p, out⟩ := w
        simp only [List.take_succ_cons, check, Bool.and_eq_true] at ok ⊢
        exact ⟨ok.1, ih ok.2⟩

-- A client with a fully checked concrete history can project a
-- local physical observation at every ordinary callback.
theorem interval {op : Direct.Transfer} (accepted : h.accepts db c q)
    (le : i ≤ j) (paid : timed q op i j) :
    Matches db c h i j (q.due op) := by
  obtain ⟨limit, charge⟩ := expected paid
  unfold History.accepts at accepted
  refine ⟨le, Nat.le_trans limit (Nat.le_of_eq (Physical.counted accepted)), ?_⟩
  rw [← charge]
  have later := consume accepted i (Nat.le_trans le limit)
  rw [Nat.zero_add] at later
  exact prefixOnly later _

-- Establish prefix stability by induction without quotient axioms.
private theorem inside {α : Type} {xs : List α} (ys : List α) {n : Nat}
    (enough : n ≤ xs.length) :
    (xs ++ ys).drop n = xs.drop n ++ ys ∧ (xs ++ ys).take n = xs.take n := by
  induction n generalizing xs with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases xs with
    | nil => cases enough
    | cons x xs =>
      have prev := ih (xs := xs) (Nat.le_of_succ_le_succ enough)
      exact ⟨prev.1, congrArg (List.cons x) prev.2⟩

-- Further calls can append publications to the transaction. An
-- interval wholly inside its checked prefix has the same page bytes.
theorem within {earlier : List (Page × Option Bytes)}
    (suffix : ∃ later, h.writes = earlier ++ later)
    (seen : Matches db c { h with writes := earlier } i j rs) :
    Matches db c h i j rs := by
  obtain ⟨later, eq⟩ := suffix
  obtain ⟨le, endAt, actual⟩ := seen
  change j ≤ earlier.length at endAt
  have left := Nat.le_trans le endAt
  have enough : j - i ≤ (earlier.drop i).length := by
    rw [List.length_drop]
    exact Nat.sub_le_sub_right endAt i
  refine ⟨le, ?_, ?_⟩
  · rw [eq, List.length_append]
    exact Nat.le_trans endAt (Nat.le_add_right _ _)
  · rw [eq, (inside later left).1, (inside later enough).2]
    exact actual

end Update.Descent.Versioned
