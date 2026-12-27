-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryStore
import EntryPath
import EntryGate
import EntryPublish
import EntryHit
import EntryAscend
import EntryWritten
import InsertPath
import EntryInsert
import EntryDelete
import LeafEraseProofs
import TreeCount

namespace Direct
open Spec Dispatch TreeEdit TreeFlow PageLog TreeFlow.Grow TreeFlow.RemovePath

variable {c : Config} {pick : Separator} {b : Instance}

theorem promoted (code : b.code = Calls.insertCode)
    (a : Source) {d r x ts} (granted : Cascade.Root c r d x ts)
    (room : r.old = none → a.n + 1 < 2 ^ 64) :
    promote b a r x := by
  cases r with
  | mk left sibling g old =>
    cases granted with
    | keep eq =>
      change sibling = none at eq
      subst sibling
      exact keep code a left g old room
    | grow k y eq grant _ =>
      change sibling = some (k, y) at eq
      subst sibling
      exact split code a left y k g old grant.p room

theorem loaded {d s a right r rs ids}
    (ran : Cascade.Traversed d s a right r rs ids) :
    s a.p = some a.page := by
  cases ran with
  | tip _ op _ => exact op.saved
  | step _ op _ _ _ _ => exact op.saved

theorem insertBytes (code : b.code = Calls.insertCode)
    (pages : PageLog.Law) (equal : c.keyWidth = c.valueWidth)
    (proof : TreeCheck.Preserve c pick) : InsertBytes b c pick := by
  constructor
  · intro d s q buf k v init input space
    let ⟨_, _, commit⟩ := proof.1 d s q buf k v init input space
    exact ⟨created code _ _ _ _ _ equal, backed commit⟩
  · intro d s h t a r rs ids x ts base cfg atRoot plan granted
    let ⟨ran, _, _, commit⟩ := proof.2.2.1 d s h t a r rs ids x ts
      base cfg atRoot plan granted
    have room : r.old = none → t.rows.length + 1 < 2 ^ 64 :=
      fun _ => Nat.lt_of_le_of_lt base.short (by decide : 2 ^ 56 < 2 ^ 64)
    have inputs : Inputs a.c d s := cfg.symm ▸ base.1
    exact ⟨loaded ran, ran, Path.routed _ ran,
      Rise.written _ pages inputs plan.plan, promoted code _ granted room,
      backed commit⟩

theorem present {t : Driver.Search} {d s hit} (opened : t.Open d s hit) :
    s t.p = some t.image := by
  cases t <;> exact opened.2.1

-- Expand the byte deletion policy at the index of the search hit.
-- This identifies the deleted row, including its key, independently
-- of which pages the caller retires or merges on its way out.
theorem dropKey {j : Job} {key xs ys}
    (hit : ∃ i value, j.a.ids = [i] ∧ j.xs[i]? = some (key, value))
    (effect : Removed j xs ys) : Dropped key xs ys := by
  obtain ⟨i, value, index, slot⟩ := hit
  obtain ⟨l, r, rfl, rfl⟩ := effect
  refine ⟨l ++ j.xs.take i, value, j.xs.drop (i + 1) ++ r, ?_, ?_⟩
  · have divide := List.take_append_drop i j.xs
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp slot
    rw [List.drop_eq_getElem_cons lt, eq] at divide
    rw [List.append_assoc, List.append_assoc,
      ← List.cons_append, ← List.append_assoc (j.xs.take i) _ r, divide]
  · unfold TreeFlow.Cut.survivorsOf
    rw [index, LeafErase.survivors_one]
    simp only [List.append_assoc]

theorem deleteKey (code : b.code = Calls.deleteCode)
    (pages : PageLog.Law) (repair : TreeFlow.Repair.Law)
    (proof : TreeCheck.Preserve c pick) : DeleteKey b c pick := by
  refine ⟨noRoot code c, ?_, ?_⟩
  · intro d s h v t key allow sum init atRoot op
    let ⟨walk, _, sameTree⟩ :=
      proof.2.1.2 d s h v t key allow sum init atRoot op
    obtain ⟨follow, _, keep⟩ := Path.descend c.keyWidth.isNone t op walk
    exact ⟨present op, ⟨walk, follow, keep rfl⟩,
      noMatch code _ _ _ _ _ _ _, sameTree⟩
  · intro j d s h v t hs r rs ids sum root ts key init cfg atRoot
      depth single hit run grant
    let ⟨checked, calls, _, finish, before, kept, receipt⟩ :=
      proof.2.2.2 j d s h v t hs r rs ids sum root ts init cfg atRoot depth run grant
    let ⟨one, search, _⟩ := calls.2.2 single
    obtain ⟨opened, result⟩ := checked.2.2.2.2.2.2.2.2 single
    have read := present opened
    have path := (search key).1
    rw [cfg] at path result
    have follow := (Path.descend c.keyWidth.isNone t opened path).1
    have resultAt := checked.1.2.2
    rw [cfg, one] at resultAt
    have input : Inputs j.a.c d s := cfg.symm ▸ init.1
    have back := (Repair.ascend c.keyWidth.isNone pages repair input checked.2.1).2
    have installed := Publish.write init atRoot resultAt grant
    rw [one] at finish
    let ⟨valid, safe, db, wrote, saved, separate, frame,
      ys, effect, count, after⟩ := receipt
    rw [one] at count
    have positive := Nat.not_lt_of_ge
      (show 1 ≤ v.rows.length from count ▸ Nat.le_add_left 1 ys.length)
    exact ⟨read, checked, ⟨path, follow, result⟩,
      CutPath.found init.1.2.2 j.allow t opened, back,
      removed code _ _ _ _ _ _ _ _ _ positive finish,
      installed, before, kept, valid, safe, db, wrote, saved, separate, frame,
      settles valid wrote, ys, effect, dropKey hit effect, count, after⟩

end Direct
