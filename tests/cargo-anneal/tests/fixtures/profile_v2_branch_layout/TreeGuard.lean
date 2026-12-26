-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeExample
import TreeImage
import SpliceLog

namespace TreeEdit.Guard
open Spec PageLog TreeFlow TreeFlow.RemovePath
open Tree.Sample (page zeros)

def cfg : Config := ⟨32, none, some 1, fun _ _ => False⟩
noncomputable def config := byteKeys cfg
def rows : List Entry := [([2], [91]), ([5], [92])]
def last : List Entry := [([5], [92])]
def tree : View := ⟨page 1, [], rows⟩
noncomputable def buf := image config 0 rows ++ zeros 16
noncomputable def store : Store := put (fun _ => none) (page 1) (some buf)
def directory : Directory := put (fun _ => none) (page 1) (some (.leaf rows))
noncomputable def job : Job :=
  ⟨⟨config, page 1, buf, [0], page 3⟩, rows, true, true, true, []⟩

-- After removing the first row, the survivor uses exactly the merge
-- threshold. The guard can still read the old bytes. Only its drop
-- writes the new single-row tree at the same page number.
def Guarded :=
  leafSize config last = Nat.div cfg.pageSize 3 ∧ job.delayed = true ∧
  (∃ db, PageLog.execute config store job.immediate = some db ∧
    db tree.root = some buf) ∧
  ∃ db, PageLog.execute config store (job.immediate ++ job.pending) = some db ∧
    Stored config (final directory (job.immediate ++ job.pending))
      db 0 tree.root last

private theorem entry {p : Page} {n : Node} (loc : directory p = some n) :
    p = page 1 ∧ n = .leaf rows := by
  unfold directory put at loc
  split at loc
  · rename_i eq
    cases loc
    cases p
    dsimp only at eq
    exact ⟨by rw [eq.1, eq.2.1, eq.2.2], rfl⟩
  · cases loc

private theorem initial : Starts config directory store 0 tree := by
  have old : leaf config store (page 1) rows := by
    refine ⟨List.cons_ne_nil _ _, by decide, ?_, ?_, ?_, 0,
      ⟨by decide, by decide, by decide⟩, by decide, zeros 16, rfl,
      by decide, by decide⟩
    · refine .cons ?_ (.cons (fun _ m => nomatch m) .nil)
      intro x m
      cases List.eq_of_mem_singleton m
      rfl
    · change _ < 4294967296
      decide
    · intro x m
      cases m with
      | head => rfl
      | tail _ m => cases List.eq_of_mem_singleton m; rfl
  refine ⟨⟨⟨by decide, fun _ h => (by cases h), ?_⟩, ?_, ?_⟩, ⟨rfl, old⟩, ?_⟩
  · intro n eq
    cases eq
    decide
  · intro a b x y lhs rhs ne
    exact False.elim (ne ((entry lhs).1.trans (entry rhs).1.symm))
  · intro p n loc
    obtain ⟨rfl, rfl⟩ := entry loc
    exact old
  · intro p mem
    cases List.eq_of_mem_singleton mem
    exact ⟨_, rfl⟩

theorem guarded (law : TreeCheck.Production) : Guarded := by
  have delay : job.delayed = true := by rfl
  have op : job.Open directory store := by
    refine ⟨rfl, rfl, List.cons_ne_nil _ _, LeafErase.legal_single (by decide),
      fun _ => ⟨0, rfl⟩, ?_⟩
    intro _ no
    cases (Bool.and_eq_true_iff.mp delay).2.symm.trans no
  have path : Erase (byteSeparator none) job directory store job.start []
      job.reply job.immediate [page 1] := .start op
  have done : Install config (final directory job.immediate) job.reply
      (some (page 1, stale)) [] := .tree _
  let ⟨_, _, _, _, valid, keep, _, _, db, run, live, free, _,
      ys, _, _, k, height, saved⟩ :=
    (law.2.2.2 cfg).2.2.2.2 job directory store 0 tree job.start _ _ _ _ 0 _ _
      initial rfl rfl (by decide) path done
  rw [List.append_nil] at valid keep run live free saved
  let ⟨temp, step⟩ := SpliceRun.next valid
  have unchanged := (SpliceRun.unchanged step (keep delay)).1
  refine ⟨rfl, delay, ⟨temp, step.2.1, unchanged⟩, db, run, ?_⟩
  rcases height with rfl | impossible
  · let ⟨v, root, items, wf, _, _, tracked, _⟩ := saved
    have now : Starts config (final directory (job.immediate ++ job.pending))
        db 0 v := ⟨⟨initial.1.1, free, live⟩, wf, tracked⟩
    have atRoot := now.image.2
    rw [root, items] at atRoot
    have eq : some (Node.leaf last) = some (.leaf ys) := atRoot
    cases eq
    exact saved
  · cases impossible

end TreeEdit.Guard
