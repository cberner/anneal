-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafDivisionRedo

namespace LeafDivision
open Spec Dispatch SplitMir Dispatch.BranchArgs

noncomputable def adjusted (c : Config) (xs : List Entry) (i d : Nat) :=
  pack [(1, input c xs), (6, .word i), (7, .word (kb (xs.take i))),
    (8, .word (vb (xs.take i))), (59, .word d)]

theorem adjust {c : Config} {xs : List Entry} (h : Admissible xs)
    {es : List Event} {out : Data} (i d : Nat) (bound : d < xs.length)
    (next : Run body_0 out 47 (sized c xs d) es) :
    Run body_0 out 33 (adjusted c xs i d) es := by
  by_cases equal : d = i
  · subst i
    have unchanged : ¬d ≠ d := fun ne => ne rfl
    refine .no rfl unchanged (.jump rfl ?_)
    exact .trim [1, 6, 7, 8] next
  · refine .yes rfl equal (.jump rfl (.jump rfl ?_))
    exact .trim [1, 6, 7, 8, 74] (redo h bound next d 0 (Nat.zero_add _))

theorem clampRun {c : Config} {xs : List Entry} (h : Admissible xs)
    {es : List Event} {out : Data} (i : Nat)
    (bound : clamp xs.length i < xs.length)
    (next : Run body_0 out 47 (sized c xs (clamp xs.length i)) es) :
    Run body_0 out 20 (sized c xs i) es := by
  have twice : ¬2 ^ 64 ≤ 2 * 65535 := by decide
  have len : (xs.map Dispatch.pair).length = xs.length := List.length_map _
  have count : (xs.map Dispatch.pair).length ≤ 2 * 65535 := by
    rw [len]
    exact h.count
  have after := adjust h i _ bound next
  unfold clamp at after
  rw [← len] at after
  refine .jump rfl (.jump rfl (.check rfl twice (.yes rfl count (.jump rfl (.jump rfl ?_)))))
  let lo := (xs.map Dispatch.pair).length - 65535
  by_cases small : i < lo
  · have fits : lo ≤ 65535 := Nat.sub_le_iff_le_add.mpr count
    rw [Nat.max_eq_right (Nat.le_of_lt small), Nat.min_eq_left fits] at after
    refine .yes rfl small (.jump rfl ?_)
    exact .trim [1, 6, 7, 8, 59] after
  · rw [Nat.max_eq_left (Nat.le_of_not_lt small)] at after
    refine .no rfl small ?_
    by_cases large : 65535 < i
    · rw [Nat.min_eq_right (Nat.le_of_lt large)] at after
      refine .yes rfl large (.jump rfl (.jump rfl ?_))
      exact .trim [1, 6, 7, 8, 59] after
    · rw [Nat.min_eq_left (Nat.le_of_not_lt large)] at after
      refine .no rfl large (.jump rfl (.jump rfl ?_))
      exact .trim [1, 6, 7, 8, 59] after

noncomputable def half (xs : List Entry) := Nat.div (payload xs) 2

noncomputable def scan (c : Config) (xs : List Entry) (i : Nat) :=
  pack [(1, input c xs), (2, .word (payload xs)), (6, .word i),
    (7, .word (kb (xs.take i))), (8, .word (vb (xs.take i))),
    (16, .range i ((xs.map Dispatch.pair).length - 1))]

theorem advanceScan {c : Config} {xs : List Entry} (h : Admissible xs)
    {es : List Event} {out : Data} (i : Nat) (room : i + 1 < xs.length)
    (stop : half xs ≤ payload (xs.take (i + 1)) →
      Run body_0 out 20 (sized c xs (i + 1)) es)
    (again : ¬half xs ≤ payload (xs.take (i + 1)) →
      Run body_0 out 5 (scan c xs (i + 1)) es) :
    Run body_0 out 5 (scan c xs i) es := by
  have hi : i < xs.length := Nat.lt_trans (Nat.lt_succ_self i) room
  have more : i < (xs.map Dispatch.pair).length - 1 := by
    rw [List.length_map]
    exact Nat.lt_sub_of_add_lt room
  have idx := pairAt (List.getElem?_eq_getElem hi)
  let ⟨k, v, sum⟩ := increments h i hi
  have count := Nat.not_le_of_gt (Nat.lt_of_lt_of_le room
    (Nat.le_trans h.count (by decide : 131070 ≤ 2 ^ 64)))
  have div : ¬(2 : Nat) = 0 := by decide
  let ⟨ka, va⟩ := grow i hi
  refine .more rfl more (.jump rfl (.index rfl idx (.jump rfl ?_)))
  refine .check rfl k (.jump rfl (.check rfl v (.check rfl count (.check rfl sum (.check rfl div ?_)))))
  by_cases hit : half xs ≤ payload (xs.take (i + 1))
  · have next := stop hit
    change half xs ≤ kb _ + vb _ at hit
    unfold sized at next
    rw [ka, va] at hit next
    refine .yes rfl hit (.jump rfl ?_)
    exact .trim [1, 6, 7, 8] next
  · have next := again hit
    change ¬half xs ≤ kb _ + vb _ at hit
    unfold scan at next
    rw [ka, va] at hit next
    refine .no rfl hit (.jump rfl ?_)
    exact .trim [1, 2, 6, 7, 8, 16] next

theorem finishScan {c : Config} {xs : List Entry} {es : List Event}
    {out : Data} (i : Nat) (room : xs.length - i ≤ 1)
    (next : Run body_0 out 20 (sized c xs i) es) :
    Run body_0 out 5 (scan c xs i) es := by
  have stop : (xs.map Dispatch.pair).length - 1 ≤ i := by
    rw [List.length_map]
    exact Nat.sub_le_iff_le_add.mpr (Nat.sub_le_iff_le_add'.mp room)
  refine .stop rfl stop (.jump rfl (.jump rfl ?_))
  exact .trim [1, 6, 7, 8] next

noncomputable def remaining (xs : List Entry) (i : Nat) :=
  half xs - payload (xs.take i)

theorem choose {c : Config} {xs : List Entry} (h : Admissible xs)
    {es : List Event} {out : Data} (tail : List Entry)
    (i : Nat) (suffix : xs.drop i = tail)
    (next : Run body_0 out 20
      (sized c xs (i + division (remaining xs i) tail)) es) :
    Run body_0 out 5 (scan c xs i) es := by
  induction tail generalizing i with
  | nil =>
    apply finishScan i _ next
    rw [← List.length_drop, suffix]
    exact Nat.zero_le _
  | cons x tail ih =>
    cases tail with
    | nil =>
      apply finishScan i _ next
      rw [← List.length_drop, suffix]
      exact Nat.le_refl 1
    | cons y rest =>
      have room : i + 1 < xs.length := by
        have space : 1 < xs.length - i := by
          rw [← List.length_drop, suffix]
          exact Nat.succ_lt_succ (Nat.succ_pos _)
        exact Nat.lt_of_not_ge fun le => Nat.not_le_of_gt space
          (Nat.sub_le_iff_le_add'.mpr le)
      have hi := Nat.lt_trans (Nat.lt_succ_self i) room
      have atI : xs[i] = x := by
        have get : (xs.drop i)[0]? = some x := by
          rw [suffix]
          rfl
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi] at get
        exact Option.some.inj get
      have sum : payload (xs.take (i + 1)) =
          payload (xs.take i) + (x.1.length + x.2.length) := by
        let ⟨ka, va⟩ := grow i hi
        change kb _ + vb _ = (kb _ + vb _) + _
        rw [ka, va, atI, Nat.add_add_add_comm]
      have same : half xs ≤ payload (xs.take (i + 1)) ↔
          remaining xs i ≤ x.1.length + x.2.length := by
        rw [sum]
        exact Nat.sub_le_iff_le_add'.symm
      rw [division] at next
      apply advanceScan h i room
      · intro stop
        rw [ite_eq_left (same.mp stop)] at next
        exact next
      · intro again
        rw [ite_eq_right (fun le => again (same.mpr le))] at next
        have drop : xs.drop (i + 1) = y :: rest := by
          rw [← List.drop_drop, suffix]
          rfl
        apply ih (i + 1) drop
        have dec : remaining xs (i + 1) =
            remaining xs i - (x.1.length + x.2.length) := by
          unfold remaining
          rw [sum, Nat.sub_sub]
        rw [dec, Nat.add_right_comm i 1, Nat.add_assoc]
        exact next

theorem calls (c : Config) (xs : List Entry) (h : Admissible xs) :
    Calls c xs := by
  let i := division (half xs) xs
  let ⟨hi, bound⟩ := Tree.split_bounds xs h.len (half xs)
  let ⟨pos, last, _⟩ := Tree.clamped h.count hi bound
  let d := clamp xs.length i
  have first : d - 1 < xs.length :=
    Nat.lt_of_le_of_lt (Nat.sub_le d _) last
  let hx := List.getElem?_eq_getElem first
  let hy := List.getElem?_eq_getElem last
  refine ⟨_, _, hx, hy, ?_⟩
  intro sep
  have sendBoth := send c xs h d pos last _ _ hx hy sep
  have scanned := clampRun h i last sendBoth
  have start := choose h xs 0 rfl (by
    rw [Nat.zero_add]
    exact scanned)
  have sum := Nat.not_le_of_gt h.space
  have sub : ¬(xs.map Dispatch.pair).length < 1 := by
    rw [List.length_map]
    exact Nat.not_lt_of_ge (Nat.le_of_lt h.len)
  unfold Trace
  refine .check rfl sum (.jump rfl (.check rfl sub (.jump rfl (.jump rfl ?_))))
  exact .trim [1, 2, 6, 7, 8, 16] start

theorem law : Law := by
  intro c xs pairs count room
  have fit := BuilderLimit.requests.1 c xs pairs room
  have size : payload xs < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit
  exact calls c xs ⟨count, room, Nat.lt_trans size (by decide)⟩

end LeafDivision
