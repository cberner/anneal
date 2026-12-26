-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeDelay

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open TreeFlow.Cascade (Held Protect)

variable {pick : Separator} {c : Config} {d e : Directory} {s : Store}
  {h : Nat} {v : View} {pins ids ps : List Page} {t : Driver.Search}
  {hs : List Driver.Hop} {rs ts : List Request} {j : Job} {r u : Reply}
  {w : Parent} {p : Page} {cmp : Compare} {xs : List Entry}

-- Forget just the callback equations to reuse the M1 execution proofs.
theorem Apply.action (a : Apply pick w p d s e r u ts ps) :
    Action w p d s e r u ts ps := by
  cases a with
  | simple act => exact .simple act
  | inner page pages keys loc saved ok act =>
    exact .inner page pages keys loc saved ok act
  | near job page ys loc saved act =>
    refine .near job page ys loc saved ?_
    cases act with
    | spare big buf space finish => exact .spare big buf space finish
    | merge small first second asc grants _ finish =>
      exact .merge small first second asc grants finish

theorem Erase.plan (a : Erase pick j d s t hs r rs ids) :
    RemovePath.Plan j d s t hs r rs ids := by
  induction a with
  | start op => exact .start op
  | step w config frame _ act ih => exact .step w config frame ih act.action

theorem Context.ascend {f : Slot} {b : Span} (a : Context f w p d e pins h v)
    (adj : Beside f w b) (limits : FillBounds.Runs) (ord : KeyOrder w.c cmp)
    (sep : Separates w.c pick) (sub : xs.Sublist f.v.rows)
    (result : Returned w.c e (peer w :: w.parent :: pins) h xs r)
    (act : Apply pick w p d s e r u ts ps) :
    (∀ q, q ∈ ps → q ∈ v.pages) ∧
    Returned w.c (final e ts) pins (h + 1) (f.surround xs) u := by
  cases act with
  | simple step =>
    refine ⟨?_, a.simple ord.trans sub result step⟩
    intro q mem
    rw [List.eq_of_mem_singleton mem, a.root]
    exact .head _
  | inner _ _ _ loc _ _ action =>
    exact ⟨a.known adj, a.inner adj ord sub loc result action⟩
  | near _ _ _ loc _ action => exact a.near limits adj ord sep sub loc result action

def Decreased (c : Config) (j : Job) (d : Directory) (pins : List Page)
    (h : Nat) (v : View) (hs : List Driver.Hop) (r : Reply) (ids : List Page) :=
  hs.length = h ∧ (∀ p, p ∈ ids → p ∈ v.pages) ∧
    ∃ xs, Removed j v.rows xs ∧ Returned c d pins h xs r

private theorem step (limits : FillBounds.Runs) (ord : KeyOrder w.c cmp)
    (sep : Separates w.c pick) (base : Inputs w.c d s)
    (hold : Reserved d pins) (safe : Safe w.c d pins (h + 1) v)
    (root : w.parent = v.root) (frame : Frame w d s t.p ids)
    (op : j.Open d s) (protect : Protect d rs ids)
    (action : Apply pick w t.p d s (final d rs) r u ts ps)
    (ih : ∀ child, Reserved d (peer w :: w.parent :: pins) →
      Safe w.c d (peer w :: w.parent :: pins) h child → t.p = child.root →
      Decreased w.c j (final d rs) (peer w :: w.parent :: pins) h child hs r ids) :
    Decreased w.c j (final d (rs ++ ts)) pins (h + 1) v
      (hs ++ [save w u]) u (ids ++ ps) := by
  have loc := frame.whereAt
  rw [root] at loc
  obtain ⟨k, f, height, opened, pages, keys, index, child⟩ :=
    focus safe ord base loc frame.child
  cases Nat.succ.inj height
  have link : Link f w t.p := ⟨index, pages, keys, child⟩
  let ⟨_, _, branch⟩ := base.2.2 _ _ loc
  have count : 2 ≤ w.n := Tree.branch_fanout branch
  let ⟨b, adj⟩ := link.beside opened count
  have sibling := opened.children b.other (Slot.other adj.member)
  have other : Held d (peer w) := adj.number.symm ▸ sibling.image.atRoot
  have away : peer w ∉ f.v.pages := by
    rw [adj.number]
    exact opened.off ord base.2.2 adj.member (.head _)
  have old := hold.cons (p := w.parent) ⟨_, frame.whereAt⟩
  have childOk := opened.child.pin away
  rw [← root] at childOk
  let ⟨length, inside, ys, removed, reply⟩ :=
    ih f.v (old.cons other) childOk child.symm
  have same := SpliceRun.preserved (d := d) (protect _ _ frame.whereAt frame.off)
  have off : w.parent ∉ pins := root.symm ▸ safe.free _ (.head _)
  have ctx : Context f w t.p d (final d rs) pins h v := by
    refine ⟨opened, link, root, off, old.after protect ?_, same.trans frame.whereAt,
      ?_, count, s, base.2.2⟩
    · intro q m bad
      exact childOk.free _ (inside _ bad) (.tail _ m)
    · intro x mem q atQ
      let ⟨nd, here⟩ := (opened.children _ (Slot.other mem)).image.tracked _ atQ
      exact SpliceRun.preserved (protect q nd here fun bad =>
        opened.off ord base.2.2 mem atQ (inside q bad))
  let ⟨added, result⟩ := ctx.ascend adj limits ord sep (removed.sub op) reply action
  rw [SpliceRun.finalApp]
  refine ⟨?_, ?_, _, ?_, result⟩
  · rw [List.length_append, length]; rfl
  · intro q mem
    cases List.mem_append.mp mem with
    | inl m => exact opened.above (inside q m)
    | inr m => exact added q m
  · rw [opened.rows]
    exact removed.surround _ _

theorem erasePath (law : PageLog.DeleteLaw) (limits : FillBounds.Runs)
    (bounds : FillBounds.Erase) (paths : PathLaw)
    (ord : KeyOrder j.a.c cmp) (sep : Separates j.a.c pick)
    (base : Inputs j.a.c d s) (hold : Reserved d pins)
    (safe : Safe j.a.c d pins h v) (root : t.p = v.root)
    (path : Erase pick j d s t hs r rs ids) :
    Decreased j.a.c j (final d (rs ++ j.pending)) pins h v hs r ids := by
  induction h generalizing v pins t hs r rs ids with
  | zero =>
    cases path with
    | start op =>
      change j.a.p = v.root at root
      have loc := op.whereAt
      rw [root] at loc
      have off : j.a.p ∉ pins := root.symm ▸ safe.free _ (.head _)
      rw [togetherAtLeaf]
      refine ⟨rfl, ?_, _, ?_, eraseLeaf law bounds base op hold off⟩
      · intro p mem
        rw [List.eq_of_mem_singleton mem, root]
        exact .head _
      · rw [(safe.image.ofLeaf loc).2]
        exact ⟨[], [], (List.append_nil _).symm, (List.append_nil _).symm⟩
    | step w _ frame _ _ =>
      change w.parent = v.root at root
      have loc := frame.whereAt
      rw [root] at loc
      cases safe.image.2.symm.trans loc
  | succ h ih =>
    have full := paths j _ _ _ _ _ _ _ base path.plan
    cases path with
    | start op =>
      change j.a.p = v.root at root
      have loc := op.whereAt
      rw [root] at loc
      cases (safe.image.ofLeaf loc).1
    | step w config frame lower act =>
      have done := paths j _ _ _ _ _ _ _ base lower.plan
      rw [← config] at ord sep base safe ⊢
      have result := step limits ord sep base hold safe root frame
        done.2.2.1 (protectAtDrop done) (act.atDrop done)
        (hs := _) fun child reserved sub eq => by
          rw [config] at sub ⊢
          exact ih reserved sub eq lower
      let ⟨height, inside, ys, edit, reply⟩ := result
      exact ⟨height, inside, ys, edit, reply.defer full⟩

end TreeEdit
