-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PaymentSpec
import Init.Data.List.TakeDrop
import Init.RCases

namespace Update.Machine.Payment
open Spec Dispatch TreeFlow PageLog

variable {τ : Type} {db : Direct.Backend τ} {c : Config} {q : Schedule}
    {h : History τ} {i j : Nat}

private theorem identity {p r} (ok : samePage p r = true) : p = r := by
  cases p
  cases r
  simp only [samePage, Bool.and_eq_true, Nat.beq_eq] at ok
  rw [ok.1.1, ok.1.2, ok.2]

private def Recorded (db : Direct.Backend τ) (c : Config)
    (state : Nat → τ) (i : Nat) (r : Request) :=
  ∃ out, effect c (db.read (state i)) r.target r.op = some out ∧
    db.publish (state i) r.target out (state (i + 1))

private theorem records {rs writes state}
    (actual : ∀ i p out, writes[i]? = some (p, out) →
      db.publish (state (j + i)) p out (state (j + i + 1)))
    (seen : check c (fun k => db.read (state k)) j rs writes = true)
    {r : Request} (atIndex : rs[i]? = some r) :
    Recorded db c state (j + i) r := by
  induction rs generalizing i j writes with
  | nil => cases atIndex
  | cons a rs ih =>
    cases writes with
    | nil => cases seen
    | cons w ws =>
      obtain ⟨p, out⟩ := w
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at seen
      have page := identity seen.1.1
      subst p
      cases i with
      | zero =>
        cases atIndex
        exact ⟨out, seen.1.2, actual 0 _ _ rfl⟩
      | succ i =>
        have swap : ∀ k, j + (k + 1) = j + 1 + k :=
          fun k => Nat.add_right_comm j k 1
        rw [show j + i.succ = j + 1 + i from swap i]
        refine ih ?_ seen.2 atIndex
        intro k t after eq
        rw [← swap]
        exact actual (k + 1) t after eq

private theorem atIndex (actual : h.Valid db) (seen : h.accepts db c q)
    {r : Request} (atIndex : q.requests[i]? = some r) :
    Recorded db c h.state i r := by
  have got := records (j := 0) (db := db) (state := h.state)
    (fun k p out hit => by rw [Nat.zero_add]; exact actual k p out hit)
    seen atIndex
  rw [Nat.zero_add] at got
  exact got

private theorem many (actual : h.Valid db) (seen : h.accepts db c q)
    (n : Nat) (room : i + n ≤ q.requests.length) :
    Direct.Run db c (h.state i) ((pending q i).take n) (h.state (i + n)) := by
  induction n generalizing i with
  | zero => exact .nil _
  | succ n ih =>
    have swap : i + n.succ = i + 1 + n := Nat.add_right_comm i n 1
    rw [swap] at room ⊢
    have lt : i < q.requests.length := Nat.le_trans (Nat.le_add_right _ n) room
    have read := List.getElem?_eq_getElem lt
    obtain ⟨out, got, change⟩ := atIndex actual seen read
    unfold pending
    rw [List.drop_eq_getElem_cons lt, List.take_succ_cons]
    exact .step got change (ih room)

theorem batchRun (actual : h.Valid db) (seen : h.accepts db c q)
    (le : i ≤ j) (bound : j ≤ q.requests.length) :
    Direct.Run db c (h.state i) (batch q i j) (h.state j) := by
  have same := Nat.add_sub_of_le le
  have run := many (i := i) actual seen (j - i) (by rw [same]; exact bound)
  rw [same] at run
  exact run

theorem rest (q : Schedule) (le : i ≤ j) :
    batch q i j ++ pending q j = pending q i := by
  have split := List.take_append_drop (j - i) (q.requests.drop i)
  rw [List.drop_drop, Nat.add_sub_of_le le] at split
  exact split

end Update.Machine.Payment
