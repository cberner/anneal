-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BulkScan
import EraseTraceProofs

namespace EraseRoute
open Spec Dispatch LeafErase PageInput

-- Execute the event list in order. Every update starts from the page
-- left by the preceding event, including the fixed-width calls.
theorem execute {c : Config} {m : Data} {n : Nat} {es ss}
    (aligned : Aligned c n m es ss)
    (limit : n < 2 ^ 64) (hk : fits c.keyWidth) (hv : fits c.valueWidth)
    {page : Bytes} (count : LeafEdit.count page = n)
    (small : page.length < 2 ^ 63) (ok : UpdatesSafe page ss) :
    Applied c m es page (patch page ss) := by
  induction aligned generalizing page with
  | done => exact .done _
  | @step k i d es ss hi fit _ ih =>
    have law : EditExec.UpdateLaw k := by
      cases k
      · exact EditUpdate.value
      · exact EditUpdate.key
    have head (out : Bytes) := law _ _ page i (-Int.ofNat d) out hk hv small
      (Nat.lt_trans hi limit) (negated fit)
    unfold shifts at ok ⊢
    cases w : (if k then c.keyWidth else c.valueWidth) with
    | some x =>
      rw [w] at ok head
      exact .step (head page rfl).2.2 (ih count small ok)
    | none =>
      rw [w] at ok head
      let cur : Shift := ⟨slot none (if k then 4 else valueTable c n) i, d⟩
      change UpdatesSafe page (cur :: ss) at ok
      have pos : EditExec.pos k c.keyWidth page i = cur.pos := by
        unfold cur
        rw [EditExec.pos, count, valueTable, slot_eq c.keyWidth]
        rfl
      rw [pos] at head
      let ⟨len, num, call⟩ := head (shiftEnd page cur) (EraseTrace.patch_step ok.1).2
      exact .step call (ih (num.trans count)
        (Nat.lt_of_le_of_lt (Nat.le_of_eq len) small) ok.2)

theorem bulk : Bulk.OnSelection Bulk.Args.Executed := by
  intro c s p xs page ids h hp small legal pos left hk hv
  have ok := Bulk.Args.bound c s p xs page ids h hp small legal pos left
  have run := Bulk.Args.patched c s p xs page ids h hp small legal pos left
  exact execute run.2 ok.limit hk hv (LeafEdit.positions h hp).1 small ok.safe.2.2.2.2.1

theorem rows {c : Config} {m : Data} {n dk dv : Nat}
    (len j : Nat) (bound : j + len ≤ n)
    (key : dk < 2 ^ 63) (val : dv < 2 ^ 63)
    {es ss} (rest : Aligned c n m es ss) :
    Aligned c n m (updates m dk dv j len ++ es)
      (adjustments c (valueTable c n) len j [] dk dv ++ ss) := by
  induction len generalizing j with
  | zero => exact rest
  | succ len ih =>
    have hi : j < n := Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.succ_pos _)) bound
    have next : j + 1 + len ≤ n := by
      rw [Nat.add_right_comm]
      exact bound
    rw [adjustments, nextRemoval]
    dsimp only
    rw [List.append_assoc, List.append_assoc]
    exact .step hi key (.step hi val (ih (j + 1) next))

namespace Single
open RemoveTail

theorem executed : Executed := by
  intro c s p xs page i h hp small hk hv _ hit d a m es
  have safe : Safe true c xs.length (leafSize c xs) [d] page :=
    (erase true h hp (legal_single hit)).1
  have bound := Nat.lt_of_le_of_lt (safe.shift_bound (Nat.le_refl _)) small
  rw [List.length_singleton, ptrBytes, Nat.mul_one] at bound
  have total : last a < 2 ^ 63 := bound
  have mid : middle a < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) total
  have ptr : first a < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) mid
  refine execute ?_ (Nat.lt_trans h.2.1 (by decide)) hk hv
    (LeafEdit.positions h hp).1 small safe.2.2.2.2.1
  have tail := rows (c := c) (m := m) (n := xs.length)
    (xs.length - (i + 1)) (i + 1) (Nat.le_of_eq (Nat.add_sub_of_le hit))
    mid total .done
  rw [List.append_nil, List.append_nil] at tail
  have split := single_updates c d hit
  unfold TwoLoops at split
  rw [split]
  exact rows i 0 (by rw [Nat.zero_add]; exact Nat.le_of_lt hit) ptr mid tail

end Single

end EraseRoute
