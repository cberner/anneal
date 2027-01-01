-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiControl
import MultiEffects
import MapEditRows

namespace Ordered.Multimap
open Spec

variable {c : Config} {cmp : Compare} {d : Decode} {xs : List Entry}

theorem sorted (valid : Valid c d xs) (k : Bytes) : ordered c (membersAt d xs k) := by
  unfold membersAt
  cases h : lookup k xs with
  | none => exact List.Pairwise.nil
  | some raw => exact (valid.2.2 k raw h).2

private theorem splitCount (d : Decode) (k : Bytes) (old : Option Bytes)
    (left right : List Entry) :
    pairs d (left ++ changeValue k old right) =
      pairs d left + ((old.map d).getD []).length + pairs d right := by
  induction left with
  | nil => cases old <;> simp [changeValue, pairs]
  | cons e es ih =>
    rw [List.cons_append, pairs, ih, pairs, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

theorem bound (order : KeyOrder c cmp) (valid : Valid c d xs) (k : Bytes) :
    (membersAt d xs k).length ≤ pairs d xs := by
  obtain ⟨l, r, before, _⟩ := Edit.conserve order k none valid.1
  have eq := (congrArg (pairs d) before).trans (splitCount d k _ l r)
  rw [eq]
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem packed {ys : List Entry} {raw : Bytes} (pack : ys ≠ [] → d raw = ys) :
    (((if ys.isEmpty then none else some raw).map d).getD []) = ys := by
  cases ys with
  | nil => rfl
  | cons => exact pack (by intro eq; cases eq)

theorem publish (order : KeyOrder c cmp) (valid : Valid c d xs) (k : Bytes)
    {ys : List Entry} (asc : ordered c ys) {count : Nat} (fits : count < 2 ^ 64)
    (balance : count + (membersAt d xs k).length = pairs d xs + ys.length) :
    Published c cmp d xs k ys count := by
  intro raw encode
  let slot := if ys.isEmpty then none else some raw
  let zs := install cmp xs k raw ys
  have keep := Edit.conserve order k slot valid.1
  obtain ⟨left, right, before, after, lo, hi⟩ := keep
  have a := (congrArg (pairs d) before).trans (splitCount d k _ left right)
  have b := (congrArg (pairs d) after).trans (splitCount d k _ left right)
  have same : (slot.map d).getD [] = ys := packed encode
  rw [same] at b
  have size : pairs d zs = count := by
    change pairs d zs = _ at b
    apply Nat.add_right_cancel (m := (membersAt d xs k).length)
    rw [balance, a, b]
    unfold membersAt
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  obtain ⟨orderedRows, read⟩ := MapProof.ordered_edit order valid.1 k slot
  have here : lookup k zs = slot := (read k).trans (ite_eq_left rfl)
  have rest : ∀ q, q ≠ k → lookup q zs = lookup q xs :=
    fun q h => (read q).trans (ite_eq_right h)
  refine ⟨⟨orderedRows, size.symm ▸ fits, ?_⟩, size, ?_, ?_, rest, ⟨left, right, before, after, lo, hi⟩⟩
  · intro q value h
    by_cases eq : q = k
    · subst q
      have present := here.symm.trans h
      have decoded := congrArg (fun x => ((Option.map d x).getD [])) present
      rw [same] at decoded
      change ys = d value at decoded
      refine ⟨?_, decoded ▸ asc⟩
      intro emptyRows
      have gone := decoded.trans emptyRows
      unfold slot at present
      rw [gone] at present
      cases present
    · exact valid.2.2 q value ((rest q eq).symm.trans h)
  · unfold membersAt
    rw [here, same]
  · rw [here]
    unfold slot
    cases ys <;> simp

private theorem delta (add : Bool) (n : Nat) (v : Bytes) (old : Option Bytes)
    (left right : List Entry) {vs ys : List Entry}
    (before : vs = left ++ changeValue v old right)
    (after : ys = left ++ changeValue v (if add then some [] else none) right)
    (room : vs.length ≤ n) (fits : n < 2 ^ 64)
    (extra : add = true → old.isSome = false → n + 1 < 2 ^ 64) :
    let count := if add then (if old.isSome then n else n + 1)
      else (if old.isSome then n - 1 else n)
    (¬add ∧ old.isSome → 0 < n) ∧ count < 2 ^ 64 ∧
      count + vs.length = n + ys.length := by
  subst vs; subst ys
  cases add <;> cases old
  · exact ⟨fun h => (by cases h.2), fits, rfl⟩
  · rw [changeValue, List.length_append, List.length_cons, ← Nat.add_assoc] at room
    have pos := Nat.le_trans (Nat.le_add_left 1 _) room
    refine ⟨fun _ => pos, Nat.lt_of_le_of_lt (Nat.sub_le n 1) fits, ?_⟩
    change n - 1 + (left ++ _ :: right).length = n + (left ++ right).length
    rw [List.length_append, List.length_append, List.length_cons,
      ← Nat.add_assoc left.length, Nat.add_comm (left.length + right.length),
      ← Nat.add_assoc, Nat.sub_add_cancel pos]
  · refine ⟨fun h => False.elim (h.1 rfl), extra rfl rfl, ?_⟩
    change n + 1 + (left ++ right).length = n + (left ++ _ :: right).length
    rw [List.length_append, List.length_append, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1, Nat.add_assoc]
  · refine ⟨fun h => False.elim (h.1 rfl), fits, ?_⟩
    simp [changeValue, List.length_append]

theorem edits : Edits := by
  intro f add c cmp d xs k v l order valid fits
  let vs := membersAt d xs k
  let old := lookup v vs
  let value : Option Bytes := if add then some [] else none
  have asc := sorted valid k
  obtain ⟨left, right, before, after, lo, hi⟩ := Edit.conserve order v value asc
  obtain ⟨new, read⟩ := MapProof.ordered_edit order asc v value
  obtain ⟨safe, room, total⟩ := delta add _ v old left right before after
    (bound order valid k) valid.2.1 fits
  refine ⟨left, right, before, after, lo, hi, new, read, wrapper f add _, ?_,
    effects add cmp v l _ _ _ old left right before after rfl, safe,
    publish order valid k new room total⟩
  change Executes (input l v left right old) _
    (if add then insertCalls l vs (edit cmp v value vs) old.isSome
     else deleteCalls l vs (edit cmp v value vs) old.isSome) _
  change vs = _ at before
  change edit cmp v value vs = _ at after
  rw [after, before]
  cases add
  · exact cut f l v left right old
  · exact put f l v left right old

theorem nested : NestedChanges := by
  intro c inner cmp d s h t k v op db level root s' h' t' db' level' root' raw
    order valid initial child encode outer fits
  have asc := sorted valid k
  rw [← initial] at asc
  have new := (MapProof.ordered_edit order asc v op).1
  rw [← child.exactRows] at new
  let n := pairs d (Update.rows t)
  let before := (Update.rows t').length
  let after := (Update.rows root').length
  have room : before ≤ n := by
    unfold before; rw [initial]; exact bound order valid k
  have balance : n + after - before + before = n + after :=
    Nat.sub_add_cancel (Nat.le_trans room (Nat.le_add_right _ _))
  have small : n + after - before < 2 ^ 64 := by
    exact Nat.lt_of_add_lt_add_right (balance.symm ▸ fits : n + after - before + before < 2 ^ 64 + before)
  have p := publish order valid k new small (by rw [← initial]; exact balance) raw encode
  have eq : Update.rows root = install cmp (Update.rows t) k raw (Update.rows root') :=
    outer.exactRows
  rw [eq, ← child.exactRows]
  exact ⟨p.1, p.2.2.1, by rw [p.2.1]; exact balance, p.2.2.2.2.1⟩

end Ordered.Multimap
