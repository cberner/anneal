-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishDeleteSpec
import PublishRepair
import FrameDelete
import RemovePathRoot
import DeletePath
import CutEffect
import DispositionProofs

namespace Update.Publish
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath PageLog
open Frame

variable {b : Bool} {c : Config} {k : Bytes} {g : Data}
  {j : Job} {i : Nat} {d : Directory} {s : Store}

private theorem leaf (cfg : j.a.c = c) (one : j.single = true)
    (allow : j.allow = true) (ids : j.a.ids = [i]) :
    j.start.report c true true = j.reply.arg ∧
    cutAt j (singleAnswer ⟨c, j.a.p, j.a.page, j.a.ids.headD 0, j.a.q⟩ j.own g) =
      some j.immediate := by
  subst c
  have id : j.a.ids.headD 0 = i := by rw [ids]; rfl
  have same : Cut.mk j.a.c j.a.p j.a.page [i] j.a.q = j.a := by rw [← ids]
  have sel : j.sel = TreeFlow.one i := by rw [Job.sel, one, ids]; rfl
  unfold Job.start singleAnswer Job.reply Job.immediate Job.requests Job.delayed
  rw [id, one, allow]
  dsimp only [Driver.Search.report, TreeFlow.Single.a]
  rw [same]
  cases h : j.a.choice <;> cases e : j.own <;> constructor
  all_goals first
    | rfl
    | rw [Reply.arg, sel]; rfl
    | dsimp only [Cut.completed, Cut.fast, Cut.outcome, Bool.true_and,
        Bool.false_eq_true, ite_true, ite_false, success, subtree, cutAt,
        bind, Option.bind, number]
      rw [e]
      rfl

private theorem hit {ps : List Frame.Code}
    (read : cutAt j
      (singleAnswer ⟨c, j.a.p, j.a.page, j.a.ids.headD 0, j.a.q⟩ j.own g) =
        some j.immediate)
    (sent : CutCalls b true c k g j.start ps)
    {ys} (reports : Reports ps ys) : ys[2]?.bind (cutAt j) = some j.immediate := by
  obtain ⟨child, lo, layer, out, head, _, top⟩ := sent
  subst ps
  subst layer
  cases ys with
  | nil => cases reports
  | cons v ys =>
    cases ys with
    | nil => cases reports.2
    | cons y ys =>
      have val := lo.2.2 ys reports.2.2
      cases ys with
      | nil => cases val
      | cons u rest =>
        have atSlot : u = singleAnswer
            ⟨c, j.a.p, j.a.page, j.a.ids.headD 0, j.a.q⟩ j.own g := Option.some.inj val
        subst u
        exact read

private theorem extend {w : TreeFlow.Repair.Parent} {t r route rs ts}
    {source : Direct.Cuts.Path} {service : Direct.Cuts.Read} {u : Reply}
    (parent : w.c = c)
    (earlier : Accounts b c k g t rs j source route)
    (reply : t.report c true true = r)
    (effect : apply w t.p (repairCall service) (Guard.reply r g) = some (u.arg, ts))
    (executed : Trail.Charged b w t.p (repairCall service) (Guard.reply r g) u.arg ts) :
    Accounts b c k g (above w t (u : Reply)) (rs ++ ts) j
      (.branch w service source) (.branch w (repairCall service) route) := by
  refine ⟨?_, rfl, rfl, ⟨parent, t, u.arg, rfl, earlier.follows⟩, ?_⟩
  · rw [earlier.issued]
    rfl
  let op := repairCall service
  intro ps sent
  obtain ⟨child, down, answer, layer, out, head, _, top⟩ := sent
  subst ps
  subst layer
  have eq : ∀ ys, forwarded b true c k g t ys →
      Trail.Charged b w route.search.p op (ys.head?.getD unit) u.arg ts ∧
      apply w route.search.p op (ys.head?.getD unit) = some (u.arg, ts) := by
    intro ys got
    have data := answer.2 ys ((connected down _).mpr got)
    rw [reply] at data
    rw [data, earlier.page]
    exact ⟨executed, effect⟩
  have frame : ∀ v, atBranch b true w.a w.i route.search k v u.arg =
      atBranch b true ⟨c, w.parent, w.a.page, w.a.ps, w.a.ks⟩ w.i t k v u.arg := by
    intro v
    unfold atBranch
    rw [earlier.page, earlier.image]
    rw [← parent]
    rfl
  intro ys log
  cases ys with
  | nil => exact ⟨⟨fun bad => False.elim bad, fun bad => False.elim bad.1⟩,
      fun bad => False.elim bad⟩
  | cons x ys =>
    cases ys with
    | nil => exact ⟨⟨fun bad => False.elim bad, fun bad => False.elim bad.1⟩,
      fun bad => False.elim bad⟩
    | cons y ys =>
      dsimp only [charged, reconstructed, replay, above, forwarded, Frame.pair]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro ⟨lower, ran, after, changes, step, inner, outer, built⟩
        obtain ⟨delivered, same⟩ := (earlier.charges _ down ys lower).1.mp ran
        obtain ⟨rfl, rfl⟩ := Trail.deterministic step (eq _ delivered).1
        rw [frame] at inner
        exact ⟨⟨delivered, inner, outer⟩, by rw [built, same]⟩
      · rintro ⟨⟨delivered, inner, outer⟩, built⟩
        exact ⟨rs, (earlier.charges _ down ys rs).1.mpr ⟨delivered, rfl⟩, u.arg, ts,
          (eq _ delivered).1, by rw [frame]; exact inner, outer, built⟩
      · rintro ⟨lower, ran, after, changes, step, inner, outer, built⟩
        have before := earlier.charges _ down ys lower
        have result := eq _ (before.1.mp ran).1
        obtain ⟨rfl, rfl⟩ := Trail.deterministic step result.1
        exact ⟨lower, before.2 ran, _, _, result.2, inner, outer, built⟩

theorem account (b : Bool) (pages : PageLog.Law) (law : TreeFlow.Repair.Law)
    (input : Inputs j.a.c d s)
    (cfg : j.a.c = c) (one : j.single = true) (allow : j.allow = true)
    (ids : j.a.ids = [i]) {pick} {w : Direct.Cuts.Path}
    (ran : w.Allowed pick j d s) (k : Bytes) (g : Data) :
    let u := w.up j
    u.t.report c true true = u.r.arg ∧
      Accounts b c k g u.t u.rs j w (Route.issued j w) := by
  induction w with
  | leaf =>
    have atLeaf := leaf (g := g) cfg one allow ids
    refine ⟨atLeaf.1, rfl, rfl, rfl, ⟨rfl, rfl, cfg⟩, ?_⟩
    intro ps calls ys log
    have paid : forwarded b true c k g j.start ys →
        ys[2]?.bind (cutAt j) = some j.immediate := fun h =>
      hit atLeaf.2 calls ((connected calls _).mpr h)
    refine ⟨⟨?_, ?_⟩, fun h => h⟩
    · rintro ⟨h, eq⟩
      exact ⟨h, Option.some.inj (eq.symm.trans (paid h))⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h, paid h⟩
  | branch w op child ih =>
    obtain ⟨config, frame, lower, service⟩ := ran
    obtain ⟨reply, earlier⟩ := ih lower
    have erase := (Direct.Cuts.Path.checked lower).2
    have delete := PageLog.deleteWith pages
    have check := pathLaw pages (leafLaw (Cut.law pages delete) delete) (actionLaw pages law)
    have result := (check _ _ _ _ _ _ _ _ input erase.plan).1
    have same : Inputs w.c d s := config.symm ▸ input
    have applied : Verified w.c d s (child.up j).rs := config.symm ▸ result.1
    obtain ⟨db, step⟩ := SpliceRun.next applied
    have cur := current pages same.1 frame step result.2.1
    have sound : Sound w.c d s j.n (child.up j).t.p
        (final d (child.up j).rs) (child.up j).r := config.symm ▸ result.2.2
    obtain ⟨eq, path⟩ := receipt b pages law same cur sound service g
    exact ⟨rfl, extend (service := op) (config.trans cfg) earlier reply eq path⟩

end Update.Publish
