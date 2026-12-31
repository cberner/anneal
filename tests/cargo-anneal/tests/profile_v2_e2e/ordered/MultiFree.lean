-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiFreeSpec
import Init.RCases
import Init.Data.List.Lemmas

namespace TableProgress.Multi
open Spec Dispatch Point TableApi

-- The two release loops have different iterator types and different
-- live slots. At a back edge all three retained values have to match.
private def frame (s : Regs) (self master iter : Data) (a b : Nat) :=
  put (put (put s 1 (some self)) a (some master)) b (some iter)

private theorem expose {s : Regs} {self master iter a b}
    (owner : s 1 = some self) (guard : s a = some master) (cursor : s b = some iter) :
    ∀ i, s i = frame s self master iter a b i := by
  intro i
  unfold frame put
  split
  · subst i; exact cursor
  split
  · subst i; exact guard
  split
  · subst i; exact owner
  rfl

private def Loop (m : Method) (pc : Nat) (s : Regs) (past es : List TableApi.Event) :=
  TableApi.Path m unit ⟨[], List.reverseAux es past⟩ pc s ⟨es.map TableApi.Event.result, past⟩

private theorem pages (first rest list tracker allocator n free)
    (xs : List Data) (s : Regs) (past : List TableApi.Event)
    (owner : s 1 = some (.fields [absent, .word n, present list, tracker,
      .vector (first :: rest), transaction, present allocator, unit]))
    (guard : s 8 = some list) (cursor : s 18 = some (.vector (first :: rest))) :
    Loop .multiDrop 12 s past (release ⟨first :: rest, list, tracker, allocator⟩
      .pageNext (.vector (first :: rest)) free xs) := by
  let p : Pool := ⟨first :: rest, list, tracker, allocator⟩
  let it := Data.vector p.retired
  induction xs generalizing s past with
  | nil => exact .same (expose owner guard cursor) (.done 6 rfl)
  | cons x xs ih =>
    rw [release]
    cases free (x :: xs) with
    | true =>
      refine .same (expose owner guard cursor) (.more 9 rfl ?_)
      exact ih _ (attempt p x true :: get .pageNext it (present x) :: past) rfl rfl rfl
    | false =>
      refine .same (expose owner guard cursor) (.more 11 rfl ?_)
      exact ih _ (defer p x :: attempt p x false :: get .pageNext it (present x) :: past)
        rfl rfl rfl

private theorem drained (p : Pool) (root it free) (xs : List Data) (s : Regs)
    (past : List TableApi.Event) (owner : s 1 = some (tree {p with retired := []} root))
    (guard : s 6 = some p.list) (cursor : s 15 = some it) :
    let es := release p .drainNext it free xs
    Written .drainFreed unit (tree {p with retired := []} root) ⟨[], List.reverseAux es past⟩
      9 s ⟨es.map TableApi.Event.result, past⟩ := by
  induction xs generalizing s past with
  | nil => exact .same (expose owner guard cursor) (.done 7 rfl rfl)
  | cons x xs ih =>
    rw [release]
    cases free (x :: xs) with
    | true =>
      refine .same (expose owner guard cursor) (.more 7 rfl ?_)
      exact ih _ (attempt p x true :: get .drainNext it (present x) :: past) rfl rfl rfl
    | false =>
      refine .same (expose owner guard cursor) (.more 9 rfl ?_)
      exact ih _ (defer p x :: attempt p x false :: get .drainNext it (present x) :: past)
        rfl rfl rfl

theorem freeLaw : FreeLaw := by
  constructor
  · rintro ⟨xs, list, tracker, allocator⟩ inner n free
    cases xs with
    | nil => exact ⟨rfl, .done 7 rfl⟩
    | cons x xs =>
      let p : Pool := ⟨x :: xs, list, tracker, allocator⟩
      refine ⟨rfl, .more 11 rfl ?_⟩
      exact pages x xs list tracker allocator n free p.retired _
        [lock p, dropValue inner] rfl rfl rfl
  · rintro ⟨xs, list, tracker, allocator⟩ root it free
    cases xs with
    | nil => exact ⟨rfl, .done 5 rfl rfl⟩
    | cons x xs =>
      let p : Pool := ⟨x :: xs, list, tracker, allocator⟩
      refine ⟨rfl, .more 8 rfl ?_⟩
      exact drained p root it free p.retired _ [drain p it, lock p] rfl rfl rfl

end TableProgress.Multi
