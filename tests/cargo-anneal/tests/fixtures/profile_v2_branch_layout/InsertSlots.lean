-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeSlot
import TreeLeaves

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Lift TreeFlow.Grow

-- Recover both arrays from the interleaved child and key pushes.
-- The first child is emitted before the loop over the remaining pairs.
private def gather (b : Add) (i : Nat) (ps : List Page) (ks : List Bytes) :=
  match ps with
  | [] => []
  | p :: tail => b.emit i p (b.tail i tail ks)

private theorem after (b : Add) (i : Nat) (ps : List Page) (ks : List Bytes)
    (pos : b.l.i ≤ i) (size : ps.length = ks.length) :
    (nodes b.a (b.tail i ps ks)).map Prod.fst = ps ∧
      keys (b.tail i ps ks) = ks := by
  induction ps generalizing i ks with
  | nil => cases ks with
    | nil => exact ⟨rfl, rfl⟩
    | cons => cases size
  | cons p ps ih =>
    cases ks with
    | nil => cases size
    | cons k ks =>
      have ne : i + 1 ≠ b.l.i := Ne.symm (Nat.ne_of_lt (Nat.lt_succ_of_le pos))
      let ⟨pages, saved⟩ := ih (i + 1) ks (Nat.le_succ_of_le pos) (Nat.succ.inj size)
      rw [Add.tail, Add.emit, ite_eq_right ne]
      exact ⟨congrArg (p :: ·) pages, congrArg (k :: ·) saved⟩

private theorem pushes (b : Add) (i : Nat) (p : Page)
    (l r : List Page) (lo hi : List Bytes)
    (pos : i + l.length = b.l.i) (first : l.length = lo.length)
    (last : r.length = hi.length) :
    let items := gather b i (l ++ p :: r) (lo ++ hi)
    (nodes b.a items).map Prod.fst = l ++ b.r.left.1 :: b.y.1 :: r ∧
      keys items = lo ++ b.k :: hi := by
  induction l generalizing i lo with
  | nil =>
    cases lo with
    | cons => cases first
    | nil =>
      dsimp only [List.nil_append, gather]
      change i = b.l.i at pos
      rw [Add.emit, ite_eq_left pos]
      let ⟨pages, saved⟩ := after b i r hi (Nat.le_of_eq pos.symm) last
      exact ⟨congrArg (fun tail => b.r.left.1 :: b.y.1 :: tail) pages,
        congrArg (b.k :: ·) saved⟩
  | cons q l ih =>
    cases lo with
    | nil => cases first
    | cons key lo =>
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at pos
      have ne : i ≠ b.l.i := Nat.ne_of_lt
        (Nat.lt_of_lt_of_eq (Nat.lt_of_succ_le (Nat.le_add_right _ _)) pos)
      let ⟨pages, saved⟩ := ih (i + 1) lo pos (Nat.succ.inj first)
      dsimp only [List.cons_append, gather]
      rw [Add.emit, ite_eq_right ne]
      cases eq : l ++ p :: r with
      | nil => cases (List.append_eq_nil_iff.mp eq).2
      | cons x xs =>
        rw [eq] at pages saved
        rw [Add.tail]
        exact ⟨congrArg (q :: ·) pages, congrArg (key :: ·) saved⟩

namespace Slot

variable {f : Slot} {c : Config} {d e : Directory}
  {pins rest : List Page} {h : Nat} {t : View}

theorem Open.pushesAt (a : f.Open c d pins h t) (b : Lift.Add)
    (pages : f.pages = b.a.ps) (keys : f.keys = b.a.ks)
    (index : f.lo.length = b.l.i) :
    b.parts.pages = f.l.map View.root ++ [b.r.left.1, b.y.1] ++ f.r.map View.root ∧
    b.parts.keys = f.lo ++ [b.k] ++ f.hi := by
  have len : (f.l.map View.root).length = f.lo.length :=
    (List.length_map _).trans a.left
  have pos := (Nat.zero_add _).trans (len.trans index)
  let ⟨ps, ks⟩ := pushes b 0 f.v.root (f.l.map View.root) (f.r.map View.root)
    f.lo f.hi pos len ((List.length_map _).trans a.right)
  have eq : b.plan = gather b 0 (f.l.map View.root ++ f.v.root :: f.r.map View.root)
      (f.lo ++ f.hi) := by
    change gather b 0 b.a.ps b.a.ks = _
    rw [← pages, ← keys, Slot.pages, views, List.map_append, List.map_cons]
    rfl
  unfold Add.parts Parts.pages
  dsimp only
  rw [eq, List.append_assoc, List.append_assoc f.lo]
  exact ⟨ps, ks⟩

theorem Open.redirect (a : f.Open c d pins h t) {p : Page} {xs : List Entry}
    (tr : Transitive c) (other : f.Kept c e rest h) (put : At c e rest h p xs)
    (fit : FitsGap c f.lo f.hi f.v.rows xs) :
    Forest c e rest h (f.pages.set f.lo.length p) f.keys (f.surround xs) := by
  have length : (f.l.map View.root).length = f.lo.length :=
    (List.length_map _).trans a.left
  have updated := a.replace tr other put.single fit
  rw [List.append_assoc, List.append_nil] at updated
  rw [pages, views, List.map_append, List.map_cons, List.set_append_right _ _
    (Nat.le_of_eq length), length, Nat.sub_self]
  exact updated

theorem Open.unchanged (a : f.Open c d pins h t) :
    f.pages.set f.lo.length f.v.root = f.pages := by
  have length : (f.l.map View.root).length = f.lo.length :=
    (List.length_map _).trans a.left
  rw [pages, views, List.map_append, List.map_cons, List.set_append_right _ _
    (Nat.le_of_eq length), length, Nat.sub_self]
  rfl

end Slot
end TreeEdit
