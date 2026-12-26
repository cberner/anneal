-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchRight
import Tree

namespace Dispatch.BranchArgs
open Spec BuildMir

noncomputable def middle (a : BranchArgs) (cut total : Nat) :=
  pack [(1, a.input), (31, .word cut), (44, a.key cut),
    (49, .word total), (63, grant 0)]

def remaining (a : BranchArgs) (cut total : Nat) :=
  a.build 1 (cut + 1) (a.keys.length - cut - 1) total

theorem second (a : BranchArgs) (arity : a.ps.length = a.ks.length + 1)
    (len : a.ks.length < 2 ^ 64) (cut total : Nat)
    (h : cut < a.ks.length) :
    Run body_2 (a.pairResult cut) 46 (a.middle cut total)
      (a.remaining cut total) := by
  have hi : cut + 1 ≤ a.keys.length := by
    rw [a.sizes.2]
    exact h
  have hp : cut + 1 < a.ps.length := by
    rw [arity]
    exact Nat.succ_lt_succ h
  have add := Nat.not_le_of_gt (Nat.lt_of_le_of_lt h len)
  have sub := Nat.not_lt_of_ge (Nat.le_of_succ_le hi)
  have one := Nat.not_lt_of_ge (Nat.le_sub_of_add_le (Nat.add_comm 1 cut ▸ hi))
  let ⟨ptrAt, p⟩ := a.page (cut + 1) hp
  unfold remaining build first
  rw [p]
  refine .jump rfl (.check rfl sub (.check rfl one (.call rfl (.call rfl ?_))))
  refine .jump rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl ?_))))
  refine .check rfl sub (.check rfl one (.call rfl ?_))
  refine .trim [1, 31, 44, 63, 135, 146] ?_
  change Run _ _ 60 (pack [(1, a.input), (31, .word cut), (44, a.key cut),
    (63, grant 0), (135, grant 1), (146, writer 1)]) _
  refine .check rfl add (.index rfl ptrAt (.check rfl add (.index rfl ptrAt (.call rfl ?_))))
  refine .check rfl add (.jump rfl (.jump rfl (.jump rfl ?_)))
  refine .trim [1, 31, 44, 63, 135, 146, 180]
    (a.right arity len cut _ (cut + 1) 0 ?_ rfl)
  rw [Nat.sub_sub, Nat.add_sub_of_le hi, a.sizes.2]

noncomputable def leftCursor (a : BranchArgs) (cut total i : Nat) :=
  pack [(1, a.input), (31, .word cut), (44, a.key cut), (49, .word total),
    (63, grant 0), (74, writer 0), (92, .range i cut)]

theorem left (a : BranchArgs) (arity : a.ps.length = a.ks.length + 1)
    (len : a.ks.length < 2 ^ 64) (cut total : Nat) (h : cut < a.ks.length)
    (n i : Nat) (count : i + n = cut) :
    Run body_2 (a.pairResult cut) 35 (a.leftCursor cut total i)
      (a.writes 0 i i n ++ a.remaining cut total) := by
  induction n generalizing i with
  | zero =>
    have stop : cut ≤ i := by
      rw [← count]
      exact Nat.le_refl _
    refine .stop rfl stop (.jump rfl (.call rfl ?_))
    exact .trim [1, 31, 44, 49, 63] (a.second arity len cut total h)
  | succ n ih =>
    have more : i < cut := by
      rw [← count]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have hi := Nat.lt_trans more h
    have hp : i + 1 < a.ps.length := by
      rw [arity]
      exact Nat.succ_lt_succ hi
    have add := Nat.not_le_of_gt (Nat.lt_of_le_of_lt hi len)
    let ⟨keyAt, k⟩ := a.bytes i hi
    let ⟨ptrAt, p⟩ := a.page (i + 1) hp
    rw [writes, nth, p, k]
    refine .more rfl more (.jump rfl (.index rfl keyAt (.jump rfl ?_)))
    refine .check rfl add (.index rfl ptrAt (.check rfl add (.index rfl ptrAt ?_)))
    refine .call rfl (.jump rfl ?_)
    refine .trim [1, 31, 44, 49, 63, 74, 92] (ih (i + 1) ?_)
    rw [Nat.add_right_comm i 1 n, Nat.add_assoc]
    exact count

noncomputable def budget (a : BranchArgs) (cut first second : Nat) (flag : Prop) :=
  pack [(1, a.input), (31, .word cut), (35, .word first), (44, a.key cut),
    (58, .fields [.word second, .test flag])]

theorem beginLeft (a : BranchArgs) (arity : a.ps.length = a.ks.length + 1)
    (len : a.ks.length < 2 ^ 64) (cut firstSize secondSize : Nat)
    (h : cut < a.ks.length) (flag : Prop) :
    Run body_2 (a.pairResult cut) 21 (a.budget cut firstSize secondSize flag)
      (a.build 0 0 cut firstSize ++ a.remaining cut secondSize) := by
  have pos : 0 < a.ps.length := by
    rw [arity]
    exact Nat.succ_pos _
  let ⟨idx, num⟩ := a.page 0 pos
  unfold build first
  rw [num]
  refine .call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (.call rfl ?_))))))
  refine .trim [1, 31, 44, 49, 63, 74] ?_
  change Run _ _ 30 (pack [(1, a.input), (31, .word cut), (44, a.key cut),
    (49, .word secondSize), (63, grant 0), (74, writer 0)]) _
  refine .index rfl idx (.index rfl idx (.call rfl (.jump rfl (.jump rfl ?_))))
  exact .trim [1, 31, 44, 49, 63, 74, 92]
    (a.left arity len cut secondSize h cut 0 (Nat.zero_add _))

theorem commands (a : BranchArgs) (arity : a.ps.length = a.ks.length + 1)
    (min : 3 ≤ a.ks.length) (max : a.ks.length ≤ 131071)
    (cut : Nat) (atCut : Nat.div a.keys.length 2 = cut)
    (h : cut < a.ks.length) (firstSize : Nat)
    (safe : firstSize + a.ks[cut].length ≤ a.ks.flatten.length) :
    Trace body_2 [a.input]
      (.sum 14 (a.keys.take cut) firstSize ::
        (a.build 0 0 cut firstSize ++
          a.remaining cut (a.ks.flatten.length - firstSize - a.ks[cut].length)))
      (a.pairResult cut) := by
  have len := Nat.lt_of_le_of_lt max (by decide : 131071 < 2 ^ 64)
  have add : ¬2 ^ 64 ≤ a.keys.length + 1 := by
    rw [a.sizes.2]
    exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt
      (Nat.succ_le_succ max) (by decide))
  have same : a.nodes.length = a.keys.length + 1 := by
    rw [a.sizes.1, a.sizes.2, arity]
  have three : 3 ≤ a.keys.length := by
    rw [a.sizes.2]
    exact min
  have sub := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) safe)
  have sub' := Nat.not_lt_of_ge (Nat.le_sub_of_add_le
    ((Nat.add_comm _ firstSize).symm ▸ safe))
  let ⟨idx, key⟩ := a.bytes cut h
  unfold Trace
  refine .jump rfl (.jump rfl (.check rfl add (.yes rfl same (.jump rfl (.yes rfl three (.jump rfl ?_))))))
  have div : ¬(2 : Nat) = 0 := by decide
  refine .check rfl div (.jump rfl (.jump rfl (.jump rfl (.jump rfl ?_))))
  refine .trim [1, 31, 36] ?_
  subst cut
  change Run _ _ 14 (pack [(1, a.input), (31, .word _),
    (36, .vector (a.keys.take _))]) _
  refine .sum rfl (.index rfl idx (.jump rfl (.check rfl sub (.jump rfl (.jump rfl (.check rfl sub' ?_))))))
  refine .trim [1, 31, 35, 44, 58] ?_
  let d := Nat.div a.keys.length 2
  have tail := a.beginLeft arity len d firstSize
    (a.ks.flatten.length - firstSize - a.ks[d].length) h
    (a.ks.flatten.length - firstSize < a.ks[d].length)
  unfold budget at tail
  rw [key] at tail
  exact tail

theorem split (a : BranchArgs) (arity : a.ps.length = a.ks.length + 1)
    (min : 3 ≤ a.ks.length) (max : a.ks.length ≤ 131071) : a.Split := by
  let cut := Nat.div a.ks.length 2
  let left := a.ks.take cut
  let right := a.ks.drop (cut + 1)
  have h : cut < a.ks.length :=
    Nat.lt_trans (Nat.lt_succ_self _) (Tree.midpoint min).2
  have d : Nat.div a.keys.length 2 = cut := by
    rw [a.sizes.2]
  have front : left.length = cut := List.length_take_of_le (Nat.le_of_lt h)
  have back : right.length = a.keys.length - cut - 1 := by
    rw [a.sizes.2, Nat.sub_sub]
    exact List.length_drop
  have total : a.ks.flatten.length =
      left.flatten.length + a.ks[cut].length + right.flatten.length := by
    have whole := List.take_append_drop cut a.ks
    rw [List.drop_eq_getElem_cons h] at whole
    calc
      _ = (left ++ a.ks[cut] :: right).flatten.length :=
        congrArg (fun ks : List Bytes => ks.flatten.length) whole.symm
      _ = _ := by
        rw [List.flatten_append, List.flatten_cons, List.length_append,
          List.length_append, Nat.add_assoc]
  have safe : left.flatten.length + a.ks[cut].length ≤ a.ks.flatten.length := by
    rw [total]
    exact Nat.le_add_right _ _
  have run := a.commands arity min max cut d h left.flatten.length safe
  have map : a.keys.take cut = left.map Data.bytes := by
    rw [keys, ← List.map_take]
  rw [map, total, Nat.sub_sub, Nat.add_sub_cancel_left] at run
  unfold Split
  change Trace _ _ (.sum 14 (left.map Data.bytes) left.flatten.length ::
    (a.build 0 0 left.length left.flatten.length ++
    a.build 1 (cut + 1) right.length right.flatten.length)) _ ∧ _
  rw [front, back]
  refine ⟨run, ?_⟩
  intro key _
  unfold Trace
  exact .jump rfl (.jump rfl (.done rfl rfl))

end Dispatch.BranchArgs
