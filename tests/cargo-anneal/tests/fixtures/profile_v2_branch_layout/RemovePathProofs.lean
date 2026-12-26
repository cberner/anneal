-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemovePathSpec
import RemovePathRoot

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d : Directory} {s db : Store} {p : Page} {nd : Node}
  {m n : Nat} {rs ts : List Request} {ids : List Page} {j : Job} {r : Reply}
  {k : Bytes} {xs : List Entry} {a : Pair} {t : Driver.Search}
  {hs : List Driver.Hop}

theorem calls {sum : Nat} (driver : Driver.Law) (cursor : Driver.CursorLaw)
    (base : Inputs j.a.c d s) (size : j.xs.length ≤ n) (len : hs.length < 2 ^ 64)
    (run : Checked j d s t hs r rs ids) : Calls j t hs n sum r := by
  obtain ⟨_, _, op, _, _, _, _, returned, search⟩ := run
  obtain ⟨indexed, _, move⟩ := cursor hs ⟨len, returned⟩
  obtain ⟨_, _, bulk, pop⟩ := move j.a d s j.xs t.p sum n base.1 base.2.1 base.2.2
    op.whereAt op.saved op.nonempty op.legal size
  refine ⟨indexed, fun _ => bulk j.allow j.own, ?_⟩
  intro single
  obtain ⟨i, eq⟩ := op.one single
  obtain ⟨opened, reply⟩ := search single
  refine ⟨by rw [Job.n, eq]; rfl, ?_, fun _ k found => (pop k found).2.2 j.own⟩
  intro key
  obtain ⟨path, root, _⟩ := driver.2.2.2.2 j.a.c d s key j.allow true t sum n
    base.1 base.2.1 base.2.2 opened (fun _ => (pop i eq).2.1)
  rw [reply] at root
  exact ⟨path, root, fun _ => driver.1 _ _ _⟩

-- A pending leaf always returns a tree, so each ancestor can only
-- redirect. In particular none can free or rebuild the guarded leaf.
theorem redirects {w : Parent} {e : Directory} {q : Page} {ps : List Page}
    (act : Action w p d s e (.tree q) r ts ps) :
    (∃ x, r = .tree x) ∧ ps = [w.parent] := by
  cases act with
  | simple act =>
    cases act
    exact ⟨⟨_, rfl⟩, rfl⟩
  | inner _ _ _ _ _ _ act => cases act

theorem retained (op : j.Open d s) (delay : j.delayed = true)
    (walk : Walk j d s t hs r rs ids) :
    (∃ x, r = .tree x) ∧ j.a.p ∈ ids ∧ Untouched rs j.a.p := by
  induction walk with
  | start =>
    rw [Job.immediate, ite_eq_left delay]
    exact ⟨⟨_, (delayedReply delay).1⟩, .head _, fun _ m => nomatch m⟩
  | @step w t hs r rs ids u ts ps db _ frame _ act _ _ upper ih =>
    obtain ⟨⟨q, rfl⟩, mem, same⟩ := ih
    obtain ⟨tree, parents⟩ := redirects act
    have off : j.a.p ∉ ps := by
      rw [parents]
      intro bad
      exact frame.off ((List.eq_of_mem_singleton bad) ▸ mem)
    have live := (SpliceRun.preserved same).trans op.whereAt
    exact ⟨tree, List.mem_append.mpr (.inl mem),
      SpliceRun.untouched same (upper.2.2.1 _ _ live off)⟩

theorem eraseAtDrop (cut : Cut.Law) (op : j.Open d s) (delay : j.delayed = true)
    (before : Verified j.a.c d s rs) (same : Untouched rs j.a.p)
    (support : Supported j.a.c) : Prepared j.a.c (final d rs) j.pending := by
  have fast := (delayedReply delay).2
  obtain ⟨db, step⟩ := SpliceRun.next before
  obtain ⟨page, node⟩ := SpliceRun.unchanged step same
  have valid := cut j.a _ _ _ support step.2.2.2 step.2.2.1
    (node.trans op.whereAt) (page.trans op.saved) op.nonempty op.legal
  have run := valid.2.2.2.2.2.2 true j.allow j.own j.buffer
    (fun _ => op.one (Bool.and_eq_true_iff.mp delay).1)
    (fun _ no => False.elim (Bool.noConfusion (fast.symm.trans no)))
  rw [Job.pending, ite_eq_left delay]
  unfold Cut.requests at run
  rw [ite_eq_left fast] at run
  exact run.1

theorem dropGuard {root : Option Child} (pages : PageLog.Law) (cut : Cut.Law)
    (base : Inputs j.a.c d s) (op : j.Open d s)
    (walk : Walk j d s t hs r rs ids)
    (install : Install j.a.c (final d rs) r root ts)
    (before : Verified j.a.c d s (rs ++ ts))
    (keep : Protect d (rs ++ ts) ids)
    (live : AtRoot (final d (rs ++ ts)) n root) :
    (j.delayed = true → Untouched (rs ++ ts) j.a.p) ∧
      Verified j.a.c d s ((rs ++ ts) ++ j.pending) ∧
      Protect d ((rs ++ ts) ++ j.pending) ids ∧
      AtRoot (final d ((rs ++ ts) ++ j.pending)) n root := by
  cases delay : j.delayed with
  | false =>
    rw [Job.pending, ite_eq_right (by rw [delay]; decide), List.append_nil]
    exact ⟨(fun h => nomatch h), before, keep, live⟩
  | true =>
    obtain ⟨⟨q, rfl⟩, mem, same⟩ := retained op delay walk
    cases install
    rw [List.append_nil] at before keep live ⊢
    have erase := eraseAtDrop cut op delay before same base.1
    refine ⟨fun _ => same, verified pages base.1 base.2.1 base.2.2
      (SpliceRun.combine before.1 erase), ?_, ?_⟩
    · intro p nd found off
      apply SpliceRun.untouched (keep p nd found off)
      rw [Job.pending, ite_eq_left delay]
      intro x m
      cases List.eq_of_mem_singleton m
      exact fun eq => off (eq.symm ▸ mem)
    · rw [SpliceRun.finalApp, Job.pending, ite_eq_left delay]
      have held : Held (final d rs) q := live
      rcases comparePages q j.a.p with eq | eq
      · subst q
        exact Cascade.written _ _ rfl
      · exact held.stays eq

theorem law (pages : PageLog.Law) (delete : DeleteLaw) (cut : Cut.Law)
    (repair : Repair.Law) (finish : Finish.Law) (driver : Driver.Law)
    (cursor : Driver.CursorLaw) : Law := by
  intro j d s t hs r rs ids n sum root ts base count size len plan install
  have done := pathLaw pages (leafLaw cut delete) (actionLaw pages repair)
    j d s t hs r rs ids base plan
  obtain ⟨db, _, current⟩ := next base done.1.1
  obtain ⟨placed, live, call⟩ := rootLaw pages finish _ _ _ _ _ _ _ _ _ _ _
    base count current done.1.2.2 install
  have before := verified pages base.1 base.2.1 base.2.2
    (SpliceRun.combine done.1.1.1 placed.1.1)
  have keep : Protect d (rs ++ ts) ids := by
    intro p nd found off
    have same := done.1.2.1 _ _ found off
    exact SpliceRun.untouched same (placed.2 _ _ ((SpliceRun.preserved same).trans found)
      (fun m => nomatch m))
  rw [← SpliceRun.finalApp] at live
  obtain ⟨same, finalRun, shield, rootLive⟩ := dropGuard pages cut base done.2.2.1
    done.2.1 install before keep live
  exact ⟨done, calls driver cursor base size len done,
    Nat.le_trans done.2.2.2.2.2.1 size, before, same, finalRun, shield, rootLive, call⟩

end TreeFlow.RemovePath
