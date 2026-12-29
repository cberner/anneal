-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardInsert
import UpdateResult
import TreeCount
import EntryGate
import EntryWritten

namespace Update
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog

variable {c : Config} {cmp : Compare} {pick : Spec.Separator} {b : Direct.Instance}
  {fixed : Bool}

theorem inputOfPut {d s a right r rs ids}
    (put : Put pick d s a right r rs ids) : Input a.c a.k a.v := by
  induction put with
  | tip _ op => exact op.input
  | step _ _ _ _ _ _ ih => exact ih

private theorem fits {d s h t} (base : Starts c d s h t) (r : Result) :
    r.length t.rows.length < 2 ^ 64 := by
  unfold Result.length
  split
  · exact Nat.lt_trans base.short (by decide)
  · exact Nat.lt_of_le_of_lt base.short (by decide)

theorem inserts (types : fixed = true → Point.Types fixed c) (ord : KeyOrder c cmp)
    (pages : PageLog.Law) (leaf : LeafCall.Law) (pack : TreeFlow.Rebuild.Law)
    (direct : Direct.InsertBytes b c pick) : InsertLaw fixed c cmp pick b := by
  constructor
  · intro d s q buf k v data ok space rs
    obtain ⟨create, calls⟩ := direct.1 d s q buf k v data ok space
    refine ⟨enterInsert _ _ _ _, create, insert (typed (fun h => (types h).1) ok.1)
      (typed (fun h => (types h).2) ok.2.1) c 0 [] absent,
      Public.insert (typed (fun h => (types h).1) ok.1)
        (typed (fun h => (types h).2) ok.2.1) create, strengthen calls ?_⟩
    intro db post
    obtain ⟨v', root, contents, valid, _⟩ := post
    refine output (t := none) (h := 0) (s := s) (root := some v') (level := 0) fixed ord rfl valid
      ?_ ?_ (by decide) rfl ?_
    · exact congrArg some root
    · rw [singleton, contents]; rfl
    · rw [singleton, contents]; rfl
  · intro d s h t a r rs ids x ts base config root put grant n before old writes
    obtain ⟨_, traversed, _, _, promoted, calls⟩ :=
      direct.2 d s h t a r rs ids x ts base config root put grant
    obtain ⟨guards, path⟩ :=
      insertPath fixed ord leaf pack base.1 base.image config root put
    have ok := inputOfPut put
    rw [config] at ok
    refine ⟨enterInsert _ _ _ _, path, traversed,
      Direct.Path.routed _ traversed,
      Direct.Rise.written _ pages (config.symm ▸ base.1) put.plan, promoted,
      prior guards,
      guards.1, insert (typed (fun h => (types h).1) ok.1) (typed (fun h => (types h).2) ok.2.1)
        c 1 [_] r.saved,
      fun code => Guard.deliver types ord pages base config root put grant code
        (typed (fun h => (types h).1) ok.1) (typed (fun h => (types h).2) ok.2.1)
        guards promoted, strengthen calls ?_⟩
    intro db post
    obtain ⟨ys, effect, size, v, newRoot, rows, valid, _, sorted, _⟩ := post
    have out := edited ord (orderedBefore ord base) sorted effect
    refine output (t := some t) (h := h) (root := some v) (level := if r.sibling.isSome then h + 1 else h)
      fixed ord base.2.1 valid (congrArg some newRoot) ?_ (fits base r) ?_ ?_
    · rw [singleton, rows]; exact size
    · rw [singleton]
    · rw [singleton, singleton, rows]
      exact out

end Update
