-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertLeaves
import InsertRejoin

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Cascade TreeFlow.Grow

variable {c : Config} {pick : Separator} {d : Directory} {s : Store}
  {pins ids : List Page} {h : Nat} {cmp : Compare} {t : View}
  {a : Source} {right : Bool} {r : Result} {rs : List Request}

theorem Put.plan (path : Put pick d s a right r rs ids) :
    Cascade.Plan d s a right r rs ids := by
  induction path with
  | tip tip base choice _ => exact .tip tip base choice
  | step l input _ _ off step ih => exact .step l input ih off step

theorem Reserved.after (hold : Reserved d pins) (protect : Protect d rs ids)
    (off : ∀ p, p ∈ pins → p ∉ ids) : Reserved (final d rs) pins := by
  intro p m
  let ⟨node, loc⟩ := hold p m
  exact ⟨node, (SpliceRun.preserved (protect _ _ loc (off p m))).trans loc⟩

-- At height h the child supplies a forest at height h, even after
-- splitting. Postponing root growth lets the parent install either
-- form at the same depth.
def Increased (c : Config) (d : Directory) (pins : List Page) (h : Nat)
    (t : View) (a : Source) (r : Result) (ids : List Page) :=
  ids.length = h + 1 ∧ (∀ p, p ∈ ids → p ∈ t.pages) ∧
  ∃ xs, Edited a.k a.v r t.rows xs ∧
    Forest c d pins h (returns r) (promoted r) xs

private theorem step {l : Lift.Layer} {u : Result} {ts : List Request}
    (ord : KeyOrder l.c cmp) (data : RemovePath.Inputs l.c d s)
    (hold : Reserved d pins) (safe : Safe l.c d pins (h + 1) t)
    (root : l.p = t.root) (input : Parent l d s)
    (slot : ∃ hit, Located l.c l.a.ks l.key l.i hit)
    (protect : Protect d rs ids) (outside : l.p ∉ ids)
    (act : Return l r (final d rs) u ts)
    (ih : ∀ v, Safe l.c d (t.root :: pins) h v → l.child = v.root →
      Increased l.c (final d rs) (t.root :: pins) h v l.childSource r ids) :
    Increased l.c (final d (rs ++ ts)) pins (h + 1) t l.parent u (l.p :: ids) := by
  have loc := input.whereAt
  rw [root] at loc
  obtain ⟨k, f, height, openPage, pages, keys, index, child⟩ :=
    focus safe ord data loc input.child
  cases Nat.succ.inj height
  let ⟨count, inside, xs, edited, forest⟩ := ih f.v openPage.child child.symm
  have kept := openPage.keep ord data.2.2 protect inside
  have reserved : Reserved d (t.root :: pins) := hold.cons safe.image.atRoot
  have live := reserved.after protect fun p mem touched =>
    openPage.child.free _ (inside p touched) mem
  have off : t.root ∉ pins := safe.free _ (.head _)
  have old := (SpliceRun.preserved (protect _ _ input.whereAt outside)).trans
    input.whereAt
  let ⟨hit, pos⟩ := slot
  rw [← keys, ← index] at pos
  rw [← root] at live off kept forest
  let ⟨prev, result⟩ := ascend openPage ord.trans index pages keys child old live
    off kept forest (fitsSlot pos edited.members) act
  rw [SpliceRun.finalApp]
  refine ⟨congrArg Nat.succ count, ?_, _, ?_, result⟩
  · intro p mem
    cases mem with
    | head => rw [root]; exact .head _
    | tail _ m => exact openPage.above (inside p m)
  · rw [openPage.rows]
    exact edited.surround prev _ _

theorem putPath (limits : FillBounds.Runs) (leaf : LeafLaw) (paths : PathLaw)
    (ord : KeyOrder a.c cmp) (sep : Separates a.c pick)
    (data : RemovePath.Inputs a.c d s) (hold : Reserved d pins)
    (safe : Safe a.c d pins h t) (root : a.p = t.root)
    (path : Put pick d s a right r rs ids) :
    Increased a.c (final d rs) pins h t a r ids := by
  induction h generalizing t pins a right r rs ids with
  | zero =>
    cases path with
    | tip tip op choice keys =>
      have start : tip.Start d s :=
        ⟨data.1, data.2.1, data.2.2, op.whereAt, op.saved, op.input⟩
      have proved := leaf tip d s _ _ data.1 data.2.1 data.2.2 op choice
      have loc := op.whereAt
      rw [root] at loc
      have rows := (safe.image.ofLeaf loc).2
      have off : tip.a.p ∉ pins := root.symm ▸ safe.free t.root (.head _)
      refine ⟨rfl, ?_, tip.rows, ?_,
        putLeaf limits ord.trans sep hold off start op proved.2.2.2.1 choice keys⟩
      · intro p m
        rw [List.eq_of_mem_singleton m, root]
        exact .head _
      · rw [rows]
        exact Edited.tip keys.1 proved.2.2.1
    | step l input _ _ _ _ =>
      have loc := input.whereAt
      change l.p = t.root at root
      rw [root] at loc
      cases safe.image.2.symm.trans loc
  | succ h ih =>
    cases path with
    | tip tip op _ _ =>
      have loc := op.whereAt
      rw [root] at loc
      cases (safe.image.ofLeaf loc).1
    | step l input slot lower outside action =>
      have checked := paths d s l.childSource _ _ _ _ data.1 data.2.1 data.2.2 lower.plan
      refine step ord data hold safe root input slot checked.1.2.1 outside action ?_
      intro v sub atV
      exact ih ord sep data (hold.cons safe.image.atRoot) sub atV lower

end TreeEdit
