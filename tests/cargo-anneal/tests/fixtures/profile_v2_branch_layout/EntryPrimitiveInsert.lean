-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPrimitiveInsertSpec
import EntryPrimitiveBuild
import Init.Data.List.Lemmas
import Init.Data.List.TakeDrop
import Init.Data.List.Nat.TakeDrop

namespace Direct.Primitive
open Spec TreeFlow PageLog TreeEdit TreeFlow.Grow TreeFlow.Cascade

private theorem atIndex (a : Source) (right own : Bool) (xs : List Entry)
    (pos : Nat × Bool) :
    Ensures (locate a right own xs pos) (fun t =>
      t.a = a ∧ t.right = right ∧ t.own = own ∧ (t.l.length, t.found) = pos ∧
      t.old = xs ∧ (t.found = false → t.kv = LeafCall.miss)) := by
  obtain ⟨i, hit⟩ := pos
  apply needs
  intro bounded
  have len : (xs.take i).length = i := List.length_take_of_le bounded
  have all := List.take_append_drop i xs
  cases hit with
  | false =>
    apply gives
    exact ⟨rfl, rfl, rfl, congrArg (fun n => (n, false)) len, all, fun _ => rfl⟩
  | true =>
    apply fetches
    intro kv first
    apply gives
    refine ⟨rfl, rfl, rfl, congrArg (fun n => (n, true)) len, ?_, ?_⟩
    · change (xs.take i ++ kv :: (xs.drop i).tail) = xs
      change (xs.drop i).head? = some kv at first
      cases rest : xs.drop i with
      | nil => rw [rest] at first; cases first
      | cons head tail =>
        rw [rest] at first all
        cases first
        exact all
    · intro eq
      cases eq

private theorem extremum (pick : Separator) (t : Tip) :
    Ensures (edge pick t) (Reads.Edge pick t) := by
  intro post run
  unfold edge at run ⊢
  split at run
  · rename_i h
    obtain ⟨k, ret, sep, ok⟩ := between _ _ _ post run
    refine ⟨k, ?_, ?_, ok⟩
    · rw [ite_eq_left h]
      exact ret
    · unfold Reads.Edge
      rw [ite_eq_left h]
      exact sep
  · rename_i h
    obtain ⟨k, ret, sep, ok⟩ := between _ _ _ post run
    refine ⟨k, ?_, ?_, ok⟩
    · rw [ite_eq_right h]
      exact ret
    · unfold Reads.Edge
      rw [ite_eq_right h]
      exact sep

variable {d : Directory} {pick : Separator} {f : Feed} {t : Tip}

private theorem packed (ready : t.rebuild) :
    Ensures (repack f pick d t) (fun z => z.1.Allowed t pick d) := by
  apply thenGives (leaves f pick d t.a.c t.rows 0)
  intro z valid
  obtain ⟨buf, k, n⟩ := z
  cases buf with
  | one => exact gives ⟨ready, valid⟩
  | two => exact gives ⟨ready, valid⟩

private theorem edited (f : Feed) (pick : Separator) (d : Directory) (t : Tip) :
    Ensures (editLeaf f pick d t) (fun z => z.1.Allowed t pick d) := by
  apply selects
  · intro large
    apply needs
    intro room
    apply thenGives (extremum pick t)
    intro k sep
    apply needs
    intro key
    exact gives ⟨large.1, large.2, room, key, sep⟩
  intro small
  have ordinary : t.ordinary := fun gap big => small ⟨gap, big⟩
  apply selects
  · exact fun ok => gives ⟨ordinary, ok⟩
  intro no
  apply selects
  · intro same
    apply needs
    intro room
    exact gives ⟨same.1, no, same.2, room⟩
  intro diff
  apply selects
  · intro last
    apply needs
    intro room
    apply thenGives (extremum pick t)
    intro k sep
    apply needs
    intro key
    exact gives ⟨last.1, ordinary, no, last.2, room, key, sep⟩
  · intro middle
    exact packed ⟨ordinary, no, fun hit same => diff ⟨hit, same⟩,
      fun gap last => middle ⟨gap, last⟩⟩

private theorem adjusted (f : Feed) (d : Directory) (l : Lift.Layer) (r : Result)
    (n : Nat) : Ensures (editParent f d l r n)
      (fun z => z.1.Allowed l r d ∧ Authorized f l.p z.1) := by
  unfold editParent
  cases child : r.sibling with
  | none =>
    apply selects
    · exact fun same => gives ⟨⟨child, same⟩, trivial⟩
    intro changed
    cases own : f.owns l.p with
    | false =>
      apply needs
      intro space
      exact gives ⟨⟨child, changed, space⟩, own⟩
    | true => exact gives ⟨⟨child, changed⟩, own⟩
  | some y =>
    obtain ⟨k, x⟩ := y
    apply thenGives (branches f d l.c (Lift.Add.mk l r k x).parts n)
    intro z valid
    obtain ⟨buf, last⟩ := z
    cases buf with
    | one => exact gives ⟨⟨child, valid⟩, trivial⟩
    | two => exact gives ⟨⟨child, valid⟩, trivial⟩

-- Count one leaf and one frame per branch, even when a split travels
-- all the way to the root. A replacement root is not an extra descent.
private theorem grows (f : Feed) (pick : Separator) (d : Directory) (s : Store)
    (h : Nat) (a : Source) (right : Bool) (saved : s a.p = some a.page)
    (initial : a.n = 0) :
    Ensures (push f pick d s h a right) (fun z =>
      z.1.up.ids.length = h + 1 ∧
      z.1.Allowed pick d s ∧ z.1.up.a = a ∧ z.1.up.right = right ∧ Inspected f z.1) := by
  induction h generalizing a right with
  | zero =>
    rw [push]
    apply fetches
    intro xs entry
    apply fetches
    intro pos answer
    apply thenGives (atIndex a right (f.owns a.p) xs pos)
    intro t facts
    obtain ⟨src, dir, own, idx, old, absent⟩ := facts
    subst a
    apply needs
    intro valid
    apply thenGives (edited f pick d t)
    intro z allowed
    apply gives
    have opened : t.Open d s :=
      ⟨by rw [old]; exact leaf entry, saved, valid.1,
        by rw [old]; exact valid.2.1, valid.2.2.1, absent⟩
    exact ⟨rfl, ⟨opened, valid.2.2.2, allowed⟩, rfl, dir, idx.symm ▸ answer, own⟩
  | succ n ih =>
    rw [push]
    apply fetches
    intro b entry
    apply fetches
    intro pos answer
    apply fetches
    intro q index
    apply fetches
    intro page child
    let l : Lift.Layer := ⟨⟨a.c, a.p, a.page, b.1, b.2⟩, a.sum, a.k, a.v,
                          right, pos.1, q, page⟩
    apply needs
    intro valid
    apply thenGives (ih l.childSource l.rightmost child rfl)
    intro z reached
    obtain ⟨depth, lower⟩ := reached
    apply needs
    intro fresh
    apply thenGives (adjusted f (final d z.1.up.rs) l z.1.up.r z.2)
    intro e act
    apply gives
    have parent : Parent l d s := ⟨branch entry, saved, index, valid.1⟩
    have eq : l.parent = a := by
      change { a with n := 0 } = a
      rw [← initial]
    exact ⟨congrArg Nat.succ depth,
      ⟨parent, ⟨pos.2, valid.2⟩, lower.1, lower.2.1, lower.2.2.1, fresh, act.1⟩,
      eq, rfl, ⟨pos.2, answer⟩, act.2, lower.2.2.2⟩

private theorem raised (f : Feed) (c : Config) (d : Directory)
    (u : Reads.Up) (n : Nat) :
    Ensures (raiseRoot f c d u n) (fun g => u.Space c g d) := by
  unfold raiseRoot
  cases sibling : u.r.sibling with
  | none =>
    apply gives
    intro k y eq
    rw [sibling] at eq
    cases eq
  | some x =>
    obtain ⟨k, y⟩ := x
    apply needs
    intro room
    apply gives
    intro a b eq
    rw [sibling] at eq
    cases eq
    exact room

-- Expose the continuation rule as well as bare success so a
-- client can check the actual invocation in that continuation.
theorem insertEnsures (f : Feed) (pick : Separator) (d : Directory) (s : Store)
    (c : Config) (h : Nat) (p : Page) (sum : BitVec 128) (k v : Bytes) :
    Ensures (insert f pick d s c h p sum k v) (fun z =>
      let w := z.1
      w.up.ids.length = h + 1 ∧
      w.Allowed pick d s ∧ w.up.Space c z.2 d ∧ w.up.a.c = c ∧ w.up.a.p = p ∧
      w.up.right = true ∧ w.up.a.k = k ∧ w.up.a.v = v ∧ w.up.a.sum = sum ∧
      Inspected f w) := by
  apply fetches
  intro page saved
  apply thenGives (grows f pick d s h ⟨c, p, page, sum, 0, k, v⟩ true saved rfl)
  intro z path
  apply thenGives (raised f c d z.1.up z.2)
  intro g room
  apply gives
  obtain ⟨depth, allowed, src, right, reads⟩ := path
  exact ⟨depth, allowed, room, congrArg Source.c src, congrArg Source.p src, right,
    congrArg Source.k src, congrArg Source.v src, congrArg Source.sum src, reads⟩

theorem ofInsert : InsertLaw := by
  intro f pick d s c h p sum k v success
  have run := insertEnsures f pick d s c h p sum k v
  obtain ⟨⟨w, g⟩, returned, valid⟩ := run.result success
  exact ⟨w, g, returned, valid.2⟩

end Direct.Primitive
