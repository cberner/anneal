-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkResolveSpec
import MultiFree
import Init.RCases
import Init.Data.List.Lemmas

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Regs put)
open Filter (answer)

private theorem snapshot (rows : List Entry) (ids : List Nat)
    (valid : ∀ i, i ∈ ids → i < rows.length) :
    ∃ xs : List (Nat × Entry), xs.map Prod.fst = ids ∧
      ∀ i x, (i, x) ∈ xs → rows[i]? = some x := by
  induction ids with
  | nil => exact ⟨[], rfl, fun _ _ h => nomatch h⟩
  | cons i ids ih =>
    have live := valid i (.head _)
    obtain ⟨xs, same, atSlot⟩ := ih (fun j h => valid j (.tail _ h))
    refine ⟨(i, rows[i]) :: xs, congrArg (i :: ·) same, ?_⟩
    intro j e h
    cases h with
    | head => exact List.getElem?_eq_getElem live
    | tail _ t => exact atSlot _ _ t

private theorem count (r b xs) :
    (resolve r b xs).tried ≤ xs.length ∧
    ((resolve r b xs).failure = none → (resolve r b xs).tried = xs.length) := by
  induction xs generalizing r with
  | nil => exact ⟨Nat.le.refl, fun _ => rfl⟩
  | cons pair xs ih =>
    obtain ⟨i, x⟩ := pair
    rw [resolve]
    cases r.reply r.owner x.1 with
    | error _ => exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun h => nomatch h⟩
    | ok _ => exact ⟨Nat.succ_le_succ (ih _).1, fun h => congrArg Nat.succ ((ih _).2 h)⟩

private theorem paid (r xs) : ReleasedPages r xs := by
  induction xs generalizing r with
  | nil => exact True.intro
  | cons pair xs ih =>
    obtain ⟨_, x⟩ := pair
    exact ⟨Multi.freeLaw.2 _ _, fun _ _ => ih _⟩

private def frame (s : Regs) (r : Request) (b : Batch) :=
  put (put (put s 1 (some (r.range false))) 2 (some b.data)) 29 (some b.ids)

private theorem expose {s : Regs} {r : Request} {b : Batch} (a : s 1 = some (r.range false))
    (batch : s 2 = some b.data) (it : s 29 = some b.ids) : ∀ i, s i = frame s r b i := by
  intro i
  unfold frame put
  split
  · subst i; exact it
  split
  · subst i; exact batch
  split
  · subst i; exact a
  rfl

private def Loop (r : Request) (s : Regs) (past : List Event) (t : Outcome) :=
  Written .resolveBatch (answer t.failure) ({r with owner := t.owner}.range t.failure.isSome)
    ⟨[], List.reverseAux t.events past⟩ 16 s ⟨t.events.map Event.result, past⟩

private theorem loop (r b xs s past) (a : s 1 = some (Request.range r false))
    (batch : s 2 = some (Batch.data b)) (it : s 29 = some b.ids) :
    Loop r s past (resolve r b xs) := by
  induction xs generalizing r s past with
  | nil => exact .same (expose a batch it) (.done 5 rfl rfl)
  | cons pair xs ih =>
    obtain ⟨i, x⟩ := pair
    rw [resolve]
    cases r.reply r.owner x.1 with
    | error _ => exact .same (expose a batch it) (.more 9 rfl (.done 11 rfl rfl))
    | ok old =>
      refine .same (expose a batch it) (.more 9 rfl
        (.same (expose (r := r) (b := b) rfl rfl rfl) (.more 10 rfl ?_)))
      let es := erase r b i x (ok (old.elim absent present))
      exact ih (r.next x) _ (List.reverseAux es past) rfl rfl rfl

private theorem walk (r b xs) :
    let t := resolve r b xs
    Writes .resolveBatch [r.range false, b.data] (sides r ++ t.events) (answer t.failure)
      ({r with owner := t.owner}.range t.failure.isSome) := by
  obtain ⟨cfg, a, ⟨front, l⟩, ⟨back, h⟩, reply, install⟩ := r
  cases front <;> cases back <;>
    refine ⟨rfl, .more 8 rfl (.more 6 rfl (.more 5 rfl ?_))⟩ <;>
    exact loop _ b xs _ (sides _).reverse rfl rfl rfl

theorem law : Law := by
  intro r b rows valid
  obtain ⟨xs, same, get⟩ := snapshot rows b.indexes valid.2
  have len := congrArg List.length same
  rw [List.length_map] at len
  obtain ⟨bound, full⟩ := count r b xs
  rw [len] at bound full
  exact ⟨xs, same, get, bound, full, paid .., walk ..⟩

end TableProgress.Park
