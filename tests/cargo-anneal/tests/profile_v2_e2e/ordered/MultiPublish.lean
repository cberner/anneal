-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiEditSpec
import MapEditRows
import UpdateWalk

namespace Ordered.Multimap
open Spec

variable {c v : Config} {cmp : Compare} {d after : Decode} {xs ys : Rows} {k : Bytes}

theorem found (ord : KeyOrder c cmp) (sorted : ordered c xs) (k raw) :
    lookup k xs = some raw ↔ (k, raw) ∈ xs :=
  (MapProof.find ord (t := ⟨⟨0,0,0⟩, [], xs⟩) sorted k).1 raw

theorem groupOrder (ord : KeyOrder c cmp) (valid : Valid c v d xs) (k) :
    ordered v (group d xs k) := by
  unfold group
  cases h : lookup k xs with
  | none => exact .nil
  | some raw => exact (valid.2 _ ((found ord valid.1 _ _).mp h)).2

theorem physical (ord : KeyOrder c cmp) (xs k val) : Physical c cmp xs k val := by
  intro s h t db level root pre post old new
  rw [← old] at new ⊢
  exact Update.change ord pre post new

private theorem before (ord : KeyOrder c cmp) {x y : Bytes} (lt : c.lt x y) : x ≠ y := by
  intro eq; subst y; exact MapProof.irrefl ord _ lt

private theorem weight (d : Decode) (l r : Rows) (k old) :
    total d (l ++ changeValue k old r) = total d l + total d r + (members d old).length := by
  induction l with
  | nil =>
    cases old with
    | none => exact (Nat.zero_add _).symm
    | some raw => rw [total, Nat.zero_add, Nat.add_comm]; rfl
  | cons e l ih =>
    rw [List.cons_append, total, ih, total, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

private theorem same (frame : Frame d after xs k) {part : Rows}
    (sub : ∀ e, e ∈ part → e ∈ xs) (ne : ∀ e, e ∈ part → e.1 ≠ k) :
    total after part = total d part := by
  induction part with
  | nil => rfl
  | cons e l ih =>
    rw [total, total, frame e (sub _ (.head _)) (ne _ (.head _)),
      ih (fun _ h => sub _ (.tail _ h)) (fun _ h => ne _ (.tail _ h))]

private theorem balance (ord : KeyOrder c cmp) (sorted : ordered c xs)
    (frame : Frame d after xs k) {val} (decoded : members after val = ys) :
    total after (edit cmp k val xs) + (group d xs k).length = total d xs + ys.length := by
  obtain ⟨l, r, old, new, lo, hi⟩ := Ordered.Edit.conserve ord k val sorted
  have left : total after l = total d l := by
    apply same frame
    · intro e h; rw [old]; exact List.mem_append_left _ h
    · exact fun e h => before ord (lo e h)
  have right : total after r = total d r := by
    apply same frame
    · intro e h; rw [old]; apply List.mem_append_right
      cases lookup k xs with
      | none => exact h
      | some => exact .tail _ h
    · exact fun e h => Ne.symm (before ord (hi e h))
  have oldWeight := weight d l r k (lookup k xs)
  rw [← old] at oldWeight
  rw [new, weight, oldWeight, left, right, decoded, Nat.add_right_comm]
  rfl

theorem publish (ord : KeyOrder c cmp) (valid : Valid c v d xs)
    (frame : Frame d after xs k) (sorted : ordered v ys) {raw : Bytes}
    (enc : Encodes after raw ys) : Published c v cmp d after xs k raw ys := by
  let val := pack raw ys
  let out := installed cmp xs k raw ys
  have dec : members after val = ys := by
    unfold val; cases ys with
    | nil => rfl
    | cons => exact enc (List.cons_ne_nil _ _)
  obtain ⟨asc, changeKey⟩ := MapProof.ordered_edit ord valid.1 k val
  have read : lookup k out = val := (changeKey k).trans (ite_eq_left rfl)
  have gone : lookup k out = none ↔ ys = [] := by
    rw [read]; unfold val; cases ys <;> simp [pack]
  have sameKey (q) (ne : q ≠ k) : lookup q out = lookup q xs :=
    (changeKey q).trans (ite_eq_right ne)
  refine ⟨⟨asc, ?_⟩, ?_, gone, ?_, balance ord valid.1 frame dec, physical ord _ _ _⟩
  · intro e h
    obtain ⟨q, b⟩ := e
    have here : lookup q out = some b := (found ord asc _ _).mpr h
    by_cases eq : q = k
    · subst q
      have get : after b = ys := by rw [read] at here; rw [here] at dec; exact dec
      have live : ys ≠ [] := fun empty => by cases here.symm.trans (gone.mpr empty)
      exact get.symm ▸ And.intro live sorted
    · have row := (found ord valid.1 q b).mp ((sameKey q eq).symm.trans here)
      rw [frame _ row eq]; exact valid.2 _ row
  · change members after (lookup k out) = ys
    rw [read]; exact dec
  · intro q ne
    refine ⟨sameKey q ne, ?_⟩
    change members after (lookup q out) = members d (lookup q xs)
    rw [sameKey q ne]
    cases old : lookup q xs with
    | none => rfl
    | some b => exact frame _ ((found ord valid.1 _ _).mp old) ne

end Ordered.Multimap
