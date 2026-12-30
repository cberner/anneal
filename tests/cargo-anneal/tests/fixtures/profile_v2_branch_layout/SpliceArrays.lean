-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceSaved
import RepackOld

namespace TreeEdit.Flush
open Spec PageLog TreeFlow SpliceRun Splice Repack

variable {c : Config} {d : Directory} {t : View} {h i : Nat} {pins : List Page}
  {a : Frame} {f : Slot} {p : Repair.Parent} {xs : List Arm} {x : Arm}

-- The old run is indexed by the branch reader. Project either child
-- numbers or separator bytes out of exactly those slots.
theorem copyMap {α : Type} (field : Arm → α) (source : List α) (fallback : α)
    (read : ∀ j, field (original p j) = source[j]?.getD fallback)
    {pre rest : List α} (eq : source.drop i = pre ++ rest) :
    (keepNodes p i pre.length).map field = pre := by
  induction pre generalizing i with
  | nil => rfl
  | cons y ys ih =>
    have first : source[i]? = some y := by rw [← List.head?_drop, eq]; rfl
    have next : source.drop (i + 1) = ys ++ rest := by
      rw [← List.drop_drop, eq]; rfl
    rw [List.length_cons, keepNodes, List.map_cons, read, first, ih next]
    rfl

theorem lastCopy (p : Repair.Parent) (i n : Nat) :
    keepNodes p i (n + 1) = keepNodes p i n ++ [original p (i + n)] := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [keepNodes, ih, Nat.add_right_comm i 1 n]
    rfl

theorem suffixKeys {ks : List Bytes} (eq : p.a.ks.drop i = ks) :
    let kept := keepNodes p i (ks.length + 1)
    keys kept = ks ∧ (Level.right kept).k = none := by
  have first := copyMap (p := p) Arm.key p.a.ks [] (fun _ => rfl)
    (eq.trans (List.append_nil ks).symm)
  have last : p.a.ks[i + ks.length]? = none := by
    rw [← List.getElem?_drop, eq, List.getElem?_eq_none (Nat.le_refl _)]
  dsimp only
  rw [lastCopy, keys, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
    tailArm _ (List.cons_ne_nil _ _)]
  constructor
  · rw [List.dropLast_singleton, List.append_nil]
    exact first
  · exact last

theorem adjustEnd (p : Repair.Parent) (xs : List Arm) (x : Arm) :
    adjust p (xs ++ [x]) = xs ++ [completeLast p x] := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    cases xs with
    | nil => rfl
    | cons z zs => exact congrArg (List.cons y) ih

theorem adjustedArms (p : Repair.Parent) (live : xs ≠ []) :
    (adjust p xs).map Arm.p = xs.map Arm.p ∧
    keys (adjust p xs) = keys xs ∧
    Level.right (adjust p xs) = completeLast p (Level.right xs) := by
  have same (x : Arm) : (completeLast p x).p = x.p := by
    unfold completeLast
    cases x.k <;> rfl
  have eq := adjustEnd p xs.dropLast (Level.right xs)
  rw [Level.toRight live] at eq
  rw [eq, tailArm _ (List.cons_ne_nil _ _), keys,
    List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
    List.dropLast_singleton, List.append_nil]
  refine ⟨?_, rfl, rfl⟩
  rw [List.map_append, List.map_singleton, same, ← List.map_singleton,
    ← List.map_append, Level.toRight live]

-- Replacement may change the bound in this slot. When it is the
-- last slot there is no separator array entry to overwrite.
def patched (tag : Option Bytes) : List Bytes → List Bytes
  | [] => []
  | k :: ks => tag.getD k :: ks

def lifted (tag : Option Bytes) : List Bytes → Option Bytes
  | [] => tag
  | _ :: _ => none

theorem Aligned.copied (align : Aligned a f) (slot : f.Open c d pins h t) :
    (before a.p).map Arm.p = f.l.map View.root ∧
    (before a.p).map Arm.key = f.lo ∧
    (after a.p).map Arm.p = f.r.map View.root ∧
    slots a.p = f.hi.length ∧ a.p.a.ks.drop a.p.i = f.hi := by
  have pages := align.links.symm
  rw [Slot.pages, Slot.views, List.map_append, List.map_cons] at pages
  have head : (f.l.map View.root).length = a.p.i :=
    (List.length_map _).trans align.slot
  have count : slots a.p = f.r.length := by
    rw [slots, Repair.Parent.n, pages, List.length_append, head,
      List.length_cons, List.length_map, ← Nat.add_assoc,
      Nat.add_sub_add_right, Nat.add_sub_cancel_left]
  have rest : a.p.a.ps.drop (a.p.i + 1) = f.r.map View.root ++ [] := by
    rw [← List.drop_drop, pages, List.drop_left' head, List.append_nil]
    rfl
  have index := slot.left.symm.trans align.slot
  have left := copyMap (p := a.p) Arm.p a.p.a.ps a.p.parent (fun _ => rfl)
    (i := 0) (List.drop_zero.trans pages)
  have right := copyMap (p := a.p) Arm.p a.p.a.ps a.p.parent (fun _ => rfl) rest
  have low := copyMap (p := a.p) Arm.key a.p.a.ks [] (fun _ => rfl)
    (i := 0) (pre := f.lo) (rest := f.hi)
    (List.drop_zero.trans align.bounds.symm)
  rw [head] at left
  rw [List.length_map, ← count] at right
  rw [index] at low
  refine ⟨left, low, right, count.trans slot.right, ?_⟩
  rw [← align.bounds, Slot.keys, List.drop_left' index]

theorem Aligned.stored (align : Aligned a f) (slot : f.Open c d pins h t) :
    a.stored = f.hi.head? := by
  rw [Frame.stored, Repack.key, ← List.head?_drop,
    (align.copied slot).2.2.2.2]

theorem Aligned.children (align : Aligned a f) (slot : f.Open c d pins h t)
    (live : xs ≠ []) :
    let full := Repack.children a.p xs
    full.map Arm.p = f.l.map View.root ++ xs.map Arm.p ++ f.r.map View.root ∧
    keys full = f.lo ++ keys xs ++ patched (Level.right xs).k f.hi ∧
    (Level.right full).k = lifted (Level.right xs).k f.hi := by
  let ⟨left, low, right, count, rest⟩ := align.copied slot
  let ⟨ps, ks, endAt⟩ := adjustedArms a.p live
  have someNode : adjust a.p xs ≠ [] := by
    intro eq
    rw [eq, List.map_nil] at ps
    exact live (List.map_eq_nil_iff.mp ps.symm)
  dsimp only
  rw [Repack.children, List.map_append, List.map_append, left, ps, right]
  refine ⟨rfl, ?_⟩
  rw [List.append_assoc, keys, List.dropLast_append_of_ne_nil
    (fun bad => someNode (List.append_eq_nil_iff.mp bad).1),
    List.map_append, low, tailArm _
      (fun bad => someNode (List.append_eq_nil_iff.mp bad).1),
    List.append_assoc]
  have bound := align.stored slot
  unfold Frame.stored at bound
  unfold after
  rw [count]
  cases hi : f.hi with
  | nil =>
    rw [hi] at bound
    rw [List.length_nil, keepNodes, List.append_nil, endAt]
    change _ ++ keys _ = _ ++ (_ ++ []) ∧ _ = _
    rw [ks, List.append_nil, completeLast, bound, lifted]
    cases tag : (Level.right xs).k with
    | none => exact ⟨rfl, rfl⟩
    | some key => exact ⟨rfl, tag⟩
  | cons k more =>
    rw [hi] at bound rest
    have eq : a.p.a.ks.drop (a.p.i + 1) = more := by
      rw [← List.drop_drop, rest]; rfl
    let ⟨tail, last⟩ := suffixKeys eq
    have nonempty : keepNodes a.p (a.p.i + 1) (more.length + 1) ≠ [] := by
      rw [← List.length_pos_iff, keepCount]; exact Nat.succ_pos _
    rw [List.length_cons, tailArm _ nonempty]
    change _ ++ keys _ = _ ∧ _ = _
    rw [separatorList someNode nonempty, ks, endAt, tail, last, lifted,
      patched, completeLast, bound]
    cases tag : (Level.right xs).k with
    | none => exact ⟨rfl, rfl⟩
    | some key =>
      change _ ++ (_ ++ (Level.right xs).key :: more) = _ ∧ _
      rw [Arm.key, tag]
      exact ⟨rfl, rfl⟩

end TreeEdit.Flush
