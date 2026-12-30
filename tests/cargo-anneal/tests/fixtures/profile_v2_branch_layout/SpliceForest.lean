-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceTreeSpec
import TreeSlot
import LevelChoose

namespace TreeEdit.Flush
open Spec PageLog TreeFlow Splice

-- Each arm names a complete subtree in the final directory. Leave the
-- last bound out of the branch image and carry it to the next level.
def keys (xs : List Arm) := xs.dropLast.map Arm.key
def Group (c : Config) (d : Directory) (h : Nat) (xs : List Arm)
    (rows : List Entry) :=
  Forest c d [] h (xs.map Arm.p) (keys xs) rows

variable {c : Config} {d : Directory} {h : Nat} {xs ys : List Arm}
  {x : Arm} {rows l r : List Entry}

theorem tailArm (xs : List Arm) (live : ys ≠ []) :
    Level.right (xs ++ ys) = Level.right ys := by
  unfold Level.right
  rw [List.getLast?_append, Level.getRight live]
  rfl

theorem keyList (live : xs ≠ []) :
    xs.map Arm.key = keys xs ++ [(Level.right xs).key] := by
  have eq := congrArg (List.map Arm.key) (Level.toRight live)
  rw [List.map_append] at eq
  exact eq.symm

theorem separatorList (left : xs ≠ []) (right : ys ≠ []) :
    keys (xs ++ ys) = keys xs ++ (Level.right xs).key :: keys ys := by
  unfold keys
  rw [List.dropLast_append_of_ne_nil right, List.map_append, keyList left,
    List.append_assoc]
  rfl

theorem Group.live (a : Group c d h xs rows) : xs ≠ [] := by
  obtain ⟨vs, eq, part, _⟩ := a
  obtain ⟨v, rest, rfl⟩ := firstChild part
  intro empty
  rw [empty] at eq
  cases eq

theorem single (x : Arm) (a : At c d [] h x.p rows) :
    Group c d h [x] rows := a.single

theorem Group.push (a : Group c d h ys r) (tr : Transitive c)
    (first : At c d [] h x.p l) (bound : Between c l x.key r) :
    Group c d h (x :: ys) (l ++ r) := by
  have joined := first.single.join a tr bound
  change Group c d h ([x] ++ ys) _
  unfold Group
  rw [separatorList (List.cons_ne_nil _ _) a.live]
  exact joined

-- Cut at a batch boundary. The separator removed from the left page
-- separates the entire left group from the remaining rows.
theorem Group.cut (a : Group c d h (xs ++ ys) rows) (tr : Transitive c)
    (left : xs ≠ []) (right : ys ≠ []) :
    ∃ l r, l ++ r = rows ∧ Group c d h xs l ∧ Group c d h ys r ∧
      Between c l (Level.right xs).key r := by
  obtain ⟨vs, ids, part, rfl, safe⟩ := a
  rw [separatorList left right] at part
  have pos : (keys xs).length <
      (keys xs ++ (Level.right xs).key :: keys ys).length := by
    rw [List.length_append, List.length_cons]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  obtain ⟨k, eq, front, back, bound, same⟩ :=
    Tree.split_children tr part (fun v m => (safe v m).rows) _ pos
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at eq
  cases eq
  have len : (keys xs).length + 1 = xs.length := by
    rw [← List.length_map (f := Arm.key) (as := xs), keyList left,
      List.length_append]
    rfl
  rw [List.take_left, len] at front
  have tail : (keys xs ++ (Level.right xs).key :: keys ys).drop
      ((keys xs).length + 1) = keys ys := by
    rw [← List.drop_drop, List.drop_left]
    rfl
  rw [tail, len] at back
  rw [len] at bound same
  rw [List.map_append] at ids
  refine ⟨_, _, same, ⟨vs.take xs.length, ?_, front, rfl,
    fun _ m => safe _ (List.mem_of_mem_take m)⟩,
    ⟨vs.drop xs.length, ?_, back, rfl,
      fun _ m => safe _ (List.mem_of_mem_drop m)⟩,
    bound⟩
  · rw [List.map_take, ids, List.take_left' (List.length_map Arm.p)]
  · rw [List.map_drop, ids, List.drop_left' (List.length_map Arm.p)]

end TreeEdit.Flush
