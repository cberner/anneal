-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiPublicSpec

namespace Ordered.Multimap
open Spec TableApi

private theorem buildRows (cmp v xs) (s : State) (rows : List Entry) :
    (writes rows).foldl (applyEvent cmp v xs) s =
      {s with builder := s.builder ++ rows.map Prod.fst} := by
  induction rows generalizing s with
  | nil => simp [writes]
  | cons e es ih =>
    change (writes es).foldl _ (applyEvent cmp v xs s (.append e.1)) = _
    rw [ih]
    simp [applyEvent, List.append_assoc]

private theorem inlineRows (cmp v xs) (s : State) (ys : List Entry)
    (fresh : s.builder = []) (live : ys ≠ []) :
    ([Event.call .inline].foldl (applyEvent cmp v xs)
      ((writes ys).foldl (applyEvent cmp v xs) s)).visible = ys.map Prod.fst := by
  rw [buildRows, fresh]
  cases ys with
  | nil => exact False.elim (live rfl)
  | cons => rfl

private theorem appendRows (cmp v xs) (s : State) (ys : List Entry) :
    ((writes ys).foldl (applyEvent cmp v xs) s).count = s.count := by
  rw [buildRows]

-- Specialize append to avoid function extensionality in the library law.
private theorem sequence (op : State → Event → State) (s : State) (es more : List Event) :
    (es ++ more).foldl op s = more.foldl op (es.foldl op s) := by
  induction es generalizing s with
  | nil => rfl
  | cons e _ ih => exact ih (op s e)

private theorem inserted (cmp v l xs ys n hit)
    (changed : edit cmp v (some []) xs = ys)
    (nonempty : ys ≠ [])
    (same : hit = true → xs.map Prod.fst = ys.map Prod.fst)
    (miss : xs = [] → hit = false) :
    Applied cmp v l xs n (insertCalls l xs ys hit) ys (if hit then n else n + 1) := by
  have inline : Applied cmp v l xs n
      ([.call .lookup] ++ (writes ys ++ [.call .inline]) ++ [.call .inc]) ys (n + 1) := by
    unfold Applied
    simp only [sequence, List.foldl_cons, List.foldl_nil]
    exact ⟨inlineRows cmp v xs _ ys rfl nonempty, congrArg Nat.succ (appendRows ..)⟩
  cases xs with
  | nil =>
    rw [miss rfl]
    rcases l with ⟨t, s, fit, leaf⟩
    cases s
    · subst ys; cases t <;> exact ⟨rfl, rfl⟩
    · exact inline
  | cons e es =>
    rcases l with ⟨t, s, fit, leaf⟩
    cases t
    · cases hit
      · cases s <;> cases fit
        · exact ⟨congrArg (List.map Prod.fst) changed, rfl⟩
        · exact ⟨congrArg (List.map Prod.fst) changed, rfl⟩
        · exact ⟨congrArg (List.map Prod.fst) changed, rfl⟩
        · exact inline
      · exact ⟨same rfl, rfl⟩
    · cases hit <;> exact ⟨congrArg (List.map Prod.fst) changed, rfl⟩

private theorem removed (cmp v l xs ys n hit)
    (changed : edit cmp v none xs = ys)
    (same : hit = false → xs = ys)
    (miss : xs = [] → hit = false) :
    Applied cmp v l xs n (deleteCalls l xs ys hit) ys (if hit then n - 1 else n) := by
  cases xs with
  | nil =>
    rw [miss rfl]
    subst ys
    exact ⟨rfl, rfl⟩
  | cons e es =>
    rcases l with ⟨t, s, fit, leaf⟩
    cases hit
    · cases t <;> exact ⟨congrArg (List.map Prod.fst) (same rfl), rfl⟩
    · cases ys with
      | nil => cases t <;> exact ⟨rfl, rfl⟩
      | cons y tail =>
        cases t
        · simp only [Applied, deleteCalls, List.isEmpty_cons, Bool.not_false,
            Bool.false_eq_true, ite_false, ite_true, sequence, List.foldl_cons,
            List.foldl_nil, buildRows]
          exact ⟨rfl, rfl⟩
        · cases leaf <;> cases s <;> exact ⟨congrArg (List.map Prod.fst) changed, rfl⟩

theorem effects (add : Bool) (cmp : Compare) (v : Bytes) (l : Layout) (n : Nat)
    (xs ys : List Entry) (old : Option Bytes) (left right : List Entry)
    (before : xs = left ++ changeValue v old right)
    (after : ys = left ++ changeValue v (if add then some [] else none) right)
    (changed : edit cmp v (if add then some [] else none) xs = ys) :
    Applied cmp v l xs n
      (if add then insertCalls l xs ys old.isSome else deleteCalls l xs ys old.isSome)
      ys (if add then (if old.isSome then n else n + 1) else (if old.isSome then n - 1 else n)) := by
  have miss : xs = [] → old.isSome = false := by
    intro eq
    cases old with
    | none => rfl
    | some =>
      have nil := (List.append_eq_nil_iff.mp (before.symm.trans eq)).2
      cases nil
  cases add
  · refine removed _ _ _ _ _ _ _ changed ?_ miss
    cases old
    · exact fun _ => before.trans after.symm
    · intro eq; cases eq
  · refine inserted _ _ _ _ _ _ _ changed ?_ ?_ miss
    · intro eq
      have nil := (List.append_eq_nil_iff.mp (after.symm.trans eq)).2
      cases nil
    · cases old
      · intro eq; cases eq
      · intro _
        rw [before, after, List.map_append, List.map_append]
        rfl

theorem erased (cmp l xs n) (pages : List Dispatch.Data) :
    Applied cmp [] l xs n (.call .erase :: pages.map (fun _ => Event.call .queue) ++
      [.call .subtractGroup, .call .retire]) [] (n - xs.length) := by
  induction pages with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ih

end Ordered.Multimap
