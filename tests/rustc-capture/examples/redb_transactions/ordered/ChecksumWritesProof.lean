-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ChecksumWritesClient
import PublicMapProof

namespace MVCC.ChecksumWrites
open PublicMap Reclaim TableBytes TreeStorage
open Spec (Bytes View WellFormedTree storedPage)

def Patches (s t : Spec.Store) :=
  ∀ p raw, s p = some raw →
    t p = some raw ∨ ∃ sums, Slots raw sums ∧ t p = some (patch raw sums)

variable {c : Spec.Config} {s t : Spec.Store} {p : Spec.Page}

theorem leaf (writes : Patches s t) {xs} (was : Spec.leaf c s p xs) :
    Spec.leaf c t p xs := by
  let ⟨ne, count, order, hk, hv, pad, ok, size, tail, found, rest⟩ := was
  refine ⟨ne, count, order, hk, hv, pad, ok, size, tail, ?_, rest⟩
  cases writes p _ found with
  | inl same => exact same
  | inr changed =>
    obtain ⟨sums, slots, _⟩ := changed
    have tag : (1 : BitVec 8) = 2 := Option.some.inj slots.1
    exact False.elim ((by decide : (1 : BitVec 8) ≠ 2) tag)

theorem replace (head old data fresh : Bytes) (size : head.length = 8)
    (len : old.length = fresh.length) :
    patch (head ++ old ++ data) fresh = head ++ fresh ++ data := by
  simp only [patch, List.append_assoc, List.take_left' size, List.drop_left' size,
    List.drop_left' len]

theorem branch (writes : Patches s t) {ps ks used}
    (was : Spec.branch c s p ps ks used) : ∃ next, Spec.branch c t p ps ks next := by
  let ⟨ne, count, np, fits, raw, pad, rest, sums, hr, hs, layout⟩ := was
  let ⟨ok, size, tail, found, bounds⟩ := raw
  cases writes p _ found with
  | inl same =>
    exact ⟨used, ne, count, np, fits, ⟨ok, size, tail, same, bounds⟩,
      pad, rest, sums, hr, hs, layout⟩
  | inr changed =>
    obtain ⟨fresh, slots, output⟩ := changed
    have n : Spec.readNat 2 ((used ++ tail).drop 2) = ks.length := by
      rw [layout]
      simp only [List.append_assoc]
      exact Decode.number (w := 2) count _
    have width : fresh.length = 16 * ps.length := by rw [slots.2, n, np]
    let head := [2, pad] ++ Spec.little 2 ks.length ++ rest
    have len : head.length = 8 := by
      unfold head
      rw [List.length_append, hr]
      rfl
    let keys := 8 + 24 * (ks.length + 1) + Spec.offsetBytes ks.length c.keyWidth.isSome
    let data := ps.flatMap Spec.Page.encode ++ Spec.offsets c.keyWidth keys ks ++ ks.flatten
    let next := head ++ fresh ++ data
    have eq : used = head ++ sums ++ data := by
      rw [layout]
      simp only [head, data, keys, List.append_assoc]
    have wrote : patch (used ++ tail) fresh = next ++ tail := by
      rw [eq, List.append_assoc, replace head sums _ fresh len (hs.trans width.symm)]
      exact (List.append_assoc _ _ _).symm
    have bytes : (next ++ tail).length = (used ++ tail).length := by
      rw [eq]
      simp only [next, List.length_append, width, hs]
    rw [wrote] at output
    rw [← bytes] at bounds
    refine ⟨next, ne, count, np, fits, ⟨ok, size, tail, output, bounds⟩,
      pad, rest, fresh, hr, width, ?_⟩
    simp only [next, head, data, keys, List.append_assoc]

theorem tree (writes : Patches s t) {h v} (was : WellFormedTree c s h v) :
    WellFormedTree c t h v := by
  induction h generalizing v with
  | zero => exact ⟨was.1, leaf writes was.2⟩
  | succ h ih =>
    obtain ⟨children, keys, _, top, part, rows, below, disjoint, subs⟩ := was
    obtain ⟨used, good⟩ := branch writes top
    exact ⟨children, keys, used, good, part, rows, below, disjoint,
      fun child mem => ih (subs child mem)⟩

theorem one {s : Store} {q old sums} (current : (s q).map encode = some old)
    (slots : Slots old sums) : Patches (store s) (store (Result s q old sums)) := by
  intro p raw found
  unfold store at found
  rw [store, Result, Pages.put]
  cases Nat.decEq (number p) q with
  | isFalse ne => rw [ite_eq_right ne]; exact .inl found
  | isTrue eq =>
    rw [eq, current] at found
    cases Option.some.inj found
    rw [ite_eq_left eq]
    exact .inr ⟨sums, slots, congrArg some (bytes _)⟩

theorem law : Law := by
  intro f h x j run
  induction run with
  | nil => exact ⟨.nil, fun _ _ _ held => held⟩
  | step prior p old sums current slots edit size ih =>
    refine ⟨ih.1.step (.write _ _ _ _ edit size), ?_⟩
    intro r n v held
    have valid := ih.2 r n v held
    cases v with
    | none => exact valid
    | some v => exact ⟨valid.1, tree (one current slots) valid.2.1, valid.2.2⟩

end MVCC.ChecksumWrites
