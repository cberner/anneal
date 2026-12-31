-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutDeleteSpec
import MutSearch
import ResumeCut
import GapOrder
import EntryCommit

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

variable {a : Profile} {i j : Image} {e : Entry} {l r u v : List Entry}

theorem Valid.ordered (valid : Valid a i) : Spec.ordered a.cfg i.rows := by
  unfold Image.rows
  unfold Valid at valid
  cases eq : i.view with
  | none => exact List.Pairwise.nil
  | some t =>
    rw [eq] at valid
    exact (Tree.tree_laws _ _ _ t valid.1).2.1 a.order.trans

theorem Remove.split {d} (step : Remove d l r e u v) : l ++ r = u ++ e :: v := by
  cases step
  · rfl
  · rw [List.append_assoc]
    rfl

-- The physical controller reports the right key but existential
-- prefixes. In an ordered tree there is only one cut before this key.
theorem survivors {ys : List Entry} (valid : Valid a i)
    (old : i.rows = u ++ e :: v) (effect : Direct.Dropped e.1 i.rows ys) :
    ys = u ++ v := by
  obtain ⟨l, w, r, split, erased⟩ := effect
  have asc := valid.ordered
  have cut := InsertRun.Resume.before a.order (old ▸ asc : ordered a.cfg (u ++ e :: v))
  have other := InsertRun.Resume.before a.order
    (split ▸ asc : ordered a.cfg (l ++ (e.1, w) :: r))
  obtain ⟨left, right⟩ := cut.unique other (old.symm.trans split)
  rw [left, (List.cons.inj right).2]
  exact erased

theorem deleted (valid : Valid a i) (after : Valid a j)
    (old : i.rows = u ++ e :: v) (now : j.rows = u ++ v)
    (length : j.rows.length + 1 = i.rows.length) : Deleted a i j e u v := by
  have asc : ordered a.cfg (u ++ e :: v) := old ▸ valid.ordered
  have both := InsertRun.Resume.before a.order asc
  have cut : Scan.Cut a.cmp (.before e.1) u v :=
    ⟨both.1, fun _ h => both.2 _ (.tail _ h)⟩
  have smaller : ∀ x, x ∈ u → a.cfg.lt x.1 e.1 :=
    fun _ h => MapProof.across asc h (.head _)
  have lookupAt : ∀ q, lookup q i.rows =
      if q = e.1 then some e.2 else lookup q j.rows := by
    intro q
    rw [now, old]
    exact InsertRun.update a.order smaller e.2 q
  obtain ⟨pos, log, arrived, path⟩ := recover after now cut
  refine ⟨old, now, length, ?_, ?_, cut, pos, log, arrived, path,
    resume_seek (arrived.ran absent)⟩
  · rw [lookupAt, ite_eq_left rfl]
  · intro q
    by_cases same : q = e.1
    · rw [ite_eq_left same, same, now]
      apply MapProof.lookup_miss
      intro w h
      cases List.mem_append.mp h with
      | inl before => exact MapProof.irrefl a.order e.1 (smaller (e.1, w) before)
      | inr later =>
        have sorted : ordered a.cfg (e :: v) :=
          List.Pairwise.sublist (List.sublist_append_right _ _) asc
        exact MapProof.irrefl a.order e.1 ((List.pairwise_cons.mp sorted).1 (e.1, w) later)
    · rw [ite_eq_right same, lookupAt, ite_eq_right same]

end MutCursor
