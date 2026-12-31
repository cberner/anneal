-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopLoopSpec
import Init.RCases
import Init.Data.List.Lemmas

namespace TableApi.Pop
open Spec Dispatch Point

-- The only inputs to a loop turn are the helper, old count, current
-- deletion result, saved guards, iterator and path drop flag. Show that
-- exposing them does not change *any* register at either incoming edge.
private structure Live (s : Regs) (op path key value : Data) (n : Nat) (r : Data) : Prop where
  opAt : s 1 = some op
  len : s 5 = some (.word n)
  current : s 10 = some r
  keyAt : s 11 = some (present key)
  valAt : s 12 = some value
  iter : s 29 = some (.fields [path])
  moved : s 71 = some (.word 0)

private def frame (s : Regs) (op path key value : Data) (n : Nat) (r : Data) :=
  let s := put s 1 (some op)
  let s := put s 5 (some (.word n))
  let s := put s 10 (some r)
  let s := put s 11 (some (present key))
  let s := put s 12 (some value)
  let s := put s 29 (some (.fields [path]))
  put s 71 (some (.word 0))

private theorem expose {s op path key value n r} (live : Live s op path key value n r) :
    ∀ i, s i = frame s op path key value n r i := by
  intro i
  unfold frame put
  split
  · subst i; exact live.moved
  split
  · subst i; exact live.iter
  split
  · subst i; exact live.valAt
  split
  · subst i; exact live.keyAt
  split
  · subst i; exact live.current
  split
  · subst i; exact live.len
  split
  · subst i; exact live.opAt
  rfl

private def Tail (s : Regs) (past : List Event) (answer : List Event × Data) :=
  TableApi.Path .popLeaf answer.2 ⟨[], List.reverseAux answer.1 past⟩ 11 s
    ⟨answer.1.map Event.result, past⟩

private theorem unwind {op path key value n} (positive : 0 < n)
    (fault : List Hop → Option Data) (hs : List Hop) (s : Regs) (past : List Event)
    (r : Data) (live : Live s op path key value n r) :
    Tail s past (ascend op path key value n fault hs r) := by
  induction hs generalizing s past r with
  | nil =>
    unfold ascend
    cases fault [] <;>
      exact .same (expose live) (.no 5 rfl (Nat.not_lt_of_ge positive) (.done 16 rfl))
  | cons h hs ih =>
    rw [ascend]
    cases fault (h :: hs) with
    | some e => exact .same (expose live) (.done 20 rfl)
    | none =>
      refine .same (expose live) (.more 8 rfl ?_)
      exact ih _ (repair op h r (ok h.after) :: advance path (present h.entry) :: past)
        h.after ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem complete (op path key value n hs r) :
    (ascend op path key value n (fun _ => none) hs r).2 = ok (.fields [key, value]) := by
  induction hs generalizing r with
  | nil => rfl
  | cons h hs ih => exact ih h.after

theorem loopLaw : LoopLaw := by
  intro c p sum n positive leaf i hs result key value
  refine ⟨fun _ => ⟨rfl, .done 16 rfl⟩, ?_, complete _ _ _ _ _ _ _⟩
  intro fault
  refine ⟨rfl, .more 9 rfl ?_⟩
  let op := body c p sum n
  let start := erase op leaf i (ok (.fields [result, present key, value]))
  exact unwind (op := op) (path := TreeFlow.Driver.path hs) (key := key) (value := value)
    positive fault hs _ [start] result ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TableApi.Pop
