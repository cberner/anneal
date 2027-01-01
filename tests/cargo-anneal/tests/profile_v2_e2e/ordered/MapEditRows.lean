-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MapEditSpec
import Map
import TableMetadata
import UpdateBuild

namespace Ordered.Edit
open Spec Dispatch TreeFlow Update Update.Machine Update.Table

variable {fixed : Bool} {c : Config} {cmp : Compare}

-- Locate the unique cut in the *old* leaf order. No split, page number
-- or relative position in the rebuilt tree is an input to this proof.
theorem conserve (order : KeyOrder c cmp) (k : Bytes) (value : Option Bytes)
    {xs : List Entry} (sorted : ordered c xs) :
    Conserved c k (lookup k xs) value xs (edit cmp k value xs) := by
  induction xs with
  | nil => exact ⟨[], [], rfl, rfl, fun _ h => (by cases h), fun _ h => by cases h⟩
  | cons e xs ih =>
    obtain ⟨a, b⟩ := e
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    rw [edit]
    cases rel : cmp k a with
    | less =>
      have lt := (order.less _ _).mp rel
      have hi : ∀ x, x ∈ (a, b) :: xs → c.lt k x.1 := by
        intro x member
        cases member with
        | head => exact lt
        | tail _ rest => exact order.trans _ _ _ lt (first _ rest)
      have miss : lookup k ((a, b) :: xs) = none :=
        MapProof.lookup_miss fun _ mem => MapProof.irrefl order k (hi _ mem)
      rw [miss]
      exact ⟨[], (a, b) :: xs, rfl, rfl, fun _ h => (by cases h), hi⟩
    | equal =>
      have same := (order.equal _ _).mp rel
      subst a
      rw [lookup, ite_eq_left rfl]
      exact ⟨[], xs, rfl, rfl, fun _ h => (by cases h), first⟩
    | greater =>
      have ne : k ≠ a := by
        intro eq
        cases rel.symm.trans ((order.equal _ _).mpr eq)
      rw [lookup, ite_eq_right ne]
      obtain ⟨l, r, old, new, lo, hi⟩ := ih tail
      refine ⟨(a, b) :: l, r, congrArg (List.cons (a, b)) old,
        congrArg (List.cons (a, b)) new, ?_, hi⟩
      intro x member
      cases member with
      | head => exact (order.greater _ _).mp rel
      | tail _ rest => exact lo _ rest

-- Even a client starting from the page number alone must recover
-- both the height and the contents used by the structural proof.
theorem uniqueView {db : Store} {i j : Nat} {a b : Option View}
    (first : Update.Valid c db i a) (second : Update.Valid c db j b)
    (same : a.map View.root = b.map View.root) : i = j ∧ a = b := by
  cases a <;> cases b
  · exact ⟨(show i = 0 from first).trans (show j = 0 from second).symm, rfl⟩
  · cases same
  · cases same
  · obtain ⟨depth, tree⟩ := (Decode.law.2.2 c db i _ first).2 j _ second
      (Option.some.inj same)
    exact ⟨depth, congrArg some tree⟩

theorem length {db : Store} {t : Option View} (sum : BitVec 128)
    (read : Readback.Reads fixed c cmp db t) :
    Length fixed c db
      (Plan.Trial.headerAt (t.map fun v => (v.root, sum)) (rows t).length)
      (rows t) := by
  cases t with
  | none =>
    obtain ⟨_, op, drop, size, _⟩ := read
    exact ⟨absent, ⟨rfl, op, drop⟩, size,
      fun tb name => TableRead.empty tb fixed name absent⟩
  | some t =>
    rw [Update.singleton]
    obtain ⟨_, image, stored, _, op, drop, size, _⟩ := read sum
    let p : Point.Snapshot := ⟨t.root, image⟩
    exact ⟨present p.handle, ⟨image, stored, rfl, op, drop⟩, size,
      fun tb name => TableRead.live tb fixed name ⟨0, sum.toNat⟩ p t.rows⟩

end Ordered.Edit
