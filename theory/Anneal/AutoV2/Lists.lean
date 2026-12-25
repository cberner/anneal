-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Shim

public section

/-!
# List access used by the automatic safety checker (`Anneal.AutoV2.Lists`)

`Trusted.MirSemantics.getElem?` and `setElem?` index the locals and blocks of a
body. This module states how one update changes later reads.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- `setElem?` succeeds at every index that `getElem?` can read, and changes
exactly that index. -/
theorem setElem?_spec {α : Type} :
    ∀ {xs : List α} {k : Nat} {old : α} (v : α),
      Trusted.MirSemantics.getElem? xs k = some old →
      ∃ ys, Trusted.MirSemantics.setElem? xs k v = some ys ∧
        Trusted.MirSemantics.getElem? ys k = some v ∧
        (∀ j, j ≠ k → Trusted.MirSemantics.getElem? ys j =
          Trusted.MirSemantics.getElem? xs j) ∧
        ys.length = xs.length
  | [], _, _, _, h => by injection h
  | _ :: xs, 0, _, v, _ =>
    ⟨v :: xs, rfl, rfl, fun j hj => by
      cases j with
      | zero => exact absurd rfl hj
      | succ j => rfl, rfl⟩
  | x :: xs, k + 1, old, v, h => by
    exact match setElem?_spec (xs := xs) (k := k) (old := old) v h with
    | ⟨ys, hSet, hSame, hOther, hLen⟩ => by
      refine ⟨x :: ys, ?_, hSame, ?_, ?_⟩
      · unfold Trusted.MirSemantics.setElem?
        rw [hSet]
      · intro j hj
        cases j with
        | zero => rfl
        | succ j => exact hOther j (fun he => hj (congrArg Nat.succ he))
      · exact congrArg Nat.succ hLen

/-- Facts about a successful `setElem?`. -/
theorem setElem?_some {α : Type} :
    ∀ {xs ys : List α} {k : Nat} {v : α},
      Trusted.MirSemantics.setElem? xs k v = some ys →
      Trusted.MirSemantics.getElem? ys k = some v ∧
        (∀ j, j ≠ k → Trusted.MirSemantics.getElem? ys j =
          Trusted.MirSemantics.getElem? xs j) ∧
        ys.length = xs.length
  | [], _, _, _, h => by injection h
  | x :: xs, ys, 0, v, h => by
    injection h with h
    subst h
    exact ⟨rfl, fun j hj => by
      cases j with
      | zero => exact absurd rfl hj
      | succ j => rfl, rfl⟩
  | x :: xs, ys, k + 1, v, h => by
    unfold Trusted.MirSemantics.setElem? at h
    cases hs : Trusted.MirSemantics.setElem? xs k v with
    | none => rw [hs] at h; injection h
    | some zs =>
      rw [hs] at h
      injection h with h
      subst h
      have ih := setElem?_some hs
      refine ⟨ih.1, ?_, congrArg Nat.succ ih.2.2⟩
      intro j hj
      cases j with
      | zero => rfl
      | succ j => exact ih.2.1 j (fun he => hj (congrArg Nat.succ he))

/-- `getElem?` finds an entry exactly below the length. -/
theorem getElem?_of_lt {α : Type} :
    ∀ {xs : List α} {k : Nat}, k < xs.length →
      ∃ x, Trusted.MirSemantics.getElem? xs k = some x
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, k + 1, h =>
    getElem?_of_lt (xs := xs) (k := k) (Nat.lt_of_succ_lt_succ h)

/-- `getElem?` finds an entry exactly below the length. -/
theorem lt_of_getElem? {α : Type} :
    ∀ {xs : List α} {k : Nat} {x : α},
      Trusted.MirSemantics.getElem? xs k = some x → k < xs.length
  | [], _, _, h => by injection h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: xs, _ + 1, _, h => Nat.succ_lt_succ (lt_of_getElem? (xs := xs) h)

/-- Reading at the length of a list fails. -/
theorem getElem?_length {α : Type} :
    ∀ xs : List α, Trusted.MirSemantics.getElem? xs xs.length = none
  | [] => rfl
  | _ :: xs => getElem?_length xs

/-- Entry `k` of a mapped list. -/
theorem getElem?_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat),
      Trusted.MirSemantics.getElem? (xs.map f) k =
        (Trusted.MirSemantics.getElem? xs k).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => getElem?_map f xs k

/-- Entry `k` is the head of what remains after dropping `k` entries. -/
theorem drop_of_getElem? {α : Type} :
    ∀ {xs : List α} {k : Nat} {x : α},
      Trusted.MirSemantics.getElem? xs k = some x →
      xs.drop k = x :: xs.drop (k + 1)
  | [], _, _, h => by injection h
  | _ :: _, 0, _, h => by injection h with h; subst h; rfl
  | _ :: xs, k + 1, _, h => drop_of_getElem? (xs := xs) (k := k) h

/-- Dropping up to the length leaves nothing. -/
theorem drop_length {α : Type} : ∀ xs : List α, xs.drop xs.length = []
  | [] => rfl
  | _ :: xs => drop_length xs

/-- An indexed entry is a member. -/
theorem mem_of_getElem? {α : Type} :
    ∀ {xs : List α} {k : Nat} {x : α},
      Trusted.MirSemantics.getElem? xs k = some x → x ∈ xs
  | [], _, _, h => by injection h
  | _ :: _, 0, _, h => by injection h with h; subst h; exact .head _
  | _ :: xs, k + 1, _, h => .tail _ (mem_of_getElem? (xs := xs) (k := k) h)

/-- `List.all` holds at each member. -/
theorem all_mem {α : Type} {f : α → Bool} :
    ∀ {xs : List α}, xs.all f = true → ∀ x, x ∈ xs → f x = true
  | [], _, _, h => by cases h
  | y :: ys, h, x, hx => by
    have h' : (f y && ys.all f) = true := h
    cases hx with
    | head => exact bool_and_left h'
    | tail _ ht => exact all_mem (bool_and_right h') x ht

/-- Taking the whole length changes nothing. -/
theorem take_length {α : Type} : ∀ xs : List α, xs.take xs.length = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (take_length xs)

end Anneal.AutoV2
