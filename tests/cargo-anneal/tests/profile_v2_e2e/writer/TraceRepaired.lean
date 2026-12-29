-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceMerge
import TableChoice
import RedbKernel
import GuardRemove
import FrameDelete

namespace MergeEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (c row pick)
open SplitEdit (target leafBytes key value)
open PlanDelete Descent.Client

open SplitEdit (branchBytes)

noncomputable def slot := success (.fields [pending, absent, retained])
noncomputable def leafReply := Guard.reply pending retained
noncomputable def cascade := [promoted, promoted, leafReply, leafReply, slot]

-- Feed the leaf's retained image into the branch, and the promotion
-- into the root's forwarding helper. The guard remains the same.
theorem continued {ps}
    (cuts : Frame.CutCalls false true c key retained (path.up job).t ps) :
    Frame.forwarded false true c key retained (path.up job).t cascade := by
  obtain ⟨_, leaf, _⟩ := cuts
  obtain ⟨childFrames, ⟨eq, done⟩, _⟩ := leaf
  unfold Frame.Stacked at eq
  subst childFrames
  let s : Single := ⟨c, right.root, leafBytes 2 10, 0, grant.p⟩
  have a := Frame.run (Guard.atTip (key := key) (g := retained) (own := true) false s)
  have b := Frame.run (Guard.pass (c := c) (p := right.root) (page := leafBytes 2 10)
    (key := key) (g := retained) (result := pending) false true rfl)
  have d := Frame.run (Guard.branch (i := 1) (p := right.root)
    (page := leafBytes 2 10) (key := key) (g := retained) (result := pending)
    false parent.a (collapse (target 5) 999) ⟨_, _, rfl⟩)
  have e := Frame.run (Guard.pass (c := c) (p := tree.root)
    (page := branchBytes) (key := key) (g := retained)
    (result := collapse (target 5) 999) false false rfl)
  have answer : s.a.completed (one s.i) true true s.a.choice = pending := by
    dsimp only [s]
    redb_kernel_refl
  rw [answer] at a
  exact ⟨⟨onlyChild done, executed a, executed b⟩, executed d, executed e⟩

open Descent

-- Match both the selected side of the branch and the lease on
-- the right leaf before consulting any publication or return slot.
private theorem issuedAt {route : Publish.Route}
    (h : route.Follows c job (path.up job).t) :
    ∃ op, route = .branch parent op (.tip job) := by
  cases route with
  | tip =>
    have bad : (path.up job).t = job.start := h.2.1
    cases bad
  | branch w op child =>
    obtain ⟨⟨cfg, p, bs, ps, ks⟩, i⟩ := w
    obtain ⟨config, lower, after, root, leaf⟩ := h
    change cfg = c at config
    subst cfg
    have down := Driver.Search.frame.inj root
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := down
    cases child with
    | tip j =>
      have same : j = job := leaf.1
      cases same
      exact ⟨op, rfl⟩
    | branch =>
      obtain ⟨_, _, _, bad, _⟩ := leaf
      cases bad

-- The merge must use the supplied buffer, even for a grant with
-- the same destination page. The child reply fixes the other leaf.
noncomputable def repairWith (buf : Bytes) : Publish.RepairCall :=
  .merge job.xs left.rows (leafBytes 0 8) true grant.p
    (.one ⟨grant.p, buf⟩) [] .promote

theorem paid {d : Subcall}
    (link : BoundTo true c compareWords pick backend start supply key none d) :
    d.Runs true c key cascade plan.q.subtree ∧
      d = .cut retained (.branch parent (repairWith blank) (.tip job)) := by
  cases d with
  | idle | put => cases link
  | miss =>
    exact False.elim (Table.exclusive (Table.succeeded link)
      (submit (fun _ => True) trivial))
  | cut g route =>
    obtain ⟨j, w, a, i, v, ret, ids, old, guard, ⟨ps, cuts⟩, accounts⟩ := link
    have eq : (j, w, a) = (job, path, last) :=
      (ret (fun z => z = (job, path, last))).mp (submit _ rfl)
    obtain ⟨rfl, rest⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    have ix : [0] = [i] := ids
    cases (List.cons.inj ix).1
    have entry : some (key, value) = some (key, v) := old
    cases (Prod.mk.inj (Option.some.inj entry)).2
    have same : g = retained := guard
    cases same
    obtain ⟨op, same⟩ := issuedAt accounts.follows
    have service : op = repairWith blank :=
      (Publish.Route.branch.inj (same.symm.trans accounts.issued)).2.1
    refine ⟨(accounts.charges ps cuts cascade plan.q.subtree).1.mpr
      ⟨continued cuts, rfl⟩, ?_⟩
    rw [same, service]

example (buf : Bytes) (changed : buf ≠ blank) :
    ¬BoundTo true c compareWords pick backend start supply key none
      (.cut retained (.branch parent (repairWith buf) (.tip job))) := by
  intro wrong
  have diff := (Publish.Route.branch.inj (Subcall.cut.inj (paid wrong).2).2).2.1
  have reserve := (Publish.RepairCall.merge.inj diff).2.2.2.2.2.1
  exact changed (congrArg TreeFlow.Rebuild.Grant.buf (Direct.Cuts.Buffers.one.inj reserve))

end MergeEdit
