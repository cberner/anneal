-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemovePathAction
import RemovePathRootSpec

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d : Directory} {s db : Store} {p q : Page} {m n : Nat}
  {rs ts : List Request} {ids : List Page} {j : Job} {r u : Reply} {h : Grant}
  {w : Parent} {a : Pair} {t : Driver.Search} {hs : List Driver.Hop}

theorem start (op : j.Open d s)
    (done : j.reply.arg = j.a.completed j.sel j.allow j.own j.a.choice)
    (single : j.single = true) :
    j.start.Open d s true ∧ j.start.report j.a.c j.allow true = j.reply.arg := by
  obtain ⟨i, eq⟩ := op.one single
  have lt := op.legal.2 i (eq.symm ▸ .head _)
  constructor
  · unfold Job.start
    rw [eq]
    exact ⟨op.whereAt, op.saved, Nat.le_of_lt lt, fun _ => lt⟩
  have head : j.a.ids.headD 0 = i := by rw [eq]; rfl
  have cut : Cut.mk j.a.c j.a.p j.a.page [i] j.a.q = j.a := by
    rw [← eq]
  have sel : j.sel = one i := by
    unfold Job.sel
    rw [single, eq]
    rfl
  unfold Job.start
  rw [done, head, sel]
  change (Cut.mk j.a.c j.a.p j.a.page [i] j.a.q).completed (one i)
    j.allow j.own (Cut.mk j.a.c j.a.p j.a.page [i] j.a.q).choice = _
  rw [cut]

theorem delayedReply (delay : j.delayed = true) :
    j.reply = .tree j.a.p ∧ Cut.fast j.allow j.own j.a.choice = true := by
  have yes := (Bool.and_eq_true_iff.mp delay).2
  refine ⟨?_, yes⟩
  unfold Job.reply
  cases choice : j.a.choice <;> rw [choice] at yes
  · cases yes
  · cases yes
  · rw [ite_eq_left yes]

theorem immediate (pages : PageLog.Law) (base : Inputs j.a.c d s)
    (op : j.Open d s)
    (result : ResultAt j.a.c d s j.n j.a.p j.requests [j.a.p] j.reply) :
    ResultAt j.a.c d s j.n j.a.p j.immediate [j.a.p] j.reply := by
  unfold Job.immediate
  cases delay : j.delayed with
  | false => exact result
  | true =>
    rw [(delayedReply delay).1]
    exact ⟨(empty pages base).1, (fun _ _ _ _ _ m => nomatch m), _, op.whereAt⟩

theorem pathLaw (pages : PageLog.Law) (tip : LeafLaw) (action : ActionLaw) :
    PathLaw := by
  intro j d s t hs r rs ids base plan
  induction plan with
  | start op =>
    obtain ⟨run, _, done, count, result⟩ := tip j d s base op
    have now := immediate pages base op result
    exact ⟨now, .start now, op, run, done, count, rfl,
      (fun _ m => nomatch m), start op done⟩
  | @step w t hs r rs ids u ts ps config frame lower act ih =>
    obtain ⟨result, walk, op, run, done, count, _, tagged, search⟩ := ih
    have same : Inputs w.c d s := config.symm ▸ base
    have applied : Verified w.c d s rs := config.symm ▸ result.1
    obtain ⟨db, step⟩ := SpliceRun.next applied
    have cur := current pages same.1 frame step result.2.1
    have sound : Sound w.c d s j.n t.p (final d rs) r := config.symm ▸ result.2.2
    have upper := action w t.p d s _ db j.n r u ts ps same cur (fun _ => sound) act
    refine ⟨append pages base config result upper,
      .step w config frame walk act step.2.1 cur upper, op, run, done, count,
      last _ _, ?_, ?_⟩
    · intro h m
      cases List.mem_append.mp m with
      | inl old => exact tagged h old
      | inr added =>
        cases List.eq_of_mem_singleton added
        exact returned u
    · intro single
      exact ⟨⟨frame.whereAt, frame.saved, frame.child, (search single).1,
        fun _ => returned u⟩, rfl⟩

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d e : Directory} {s db : Store} {p q : Page} {m n : Nat}
  {ts : List Request} {j : Job} {r : Reply} {g : Grant} {x : Child} {b : Parts}
  {xs : List Entry} {a : Pair}

theorem ordinary (under : Parts.Under c b) : Finish.Extra c b := by
  intro _ large
  have small := Nat.lt_of_lt_of_le under.2 (Nat.div_le_self c.pageSize 3)
  exact False.elim (Nat.lt_asymm small large)

theorem rootLaw (pages : PageLog.Law) (law : Finish.Law) : RootLaw := by
  intro c d s p m n e db r root ts base count current sound install
  cases install with
  | empty =>
    obtain ⟨xs, found, size⟩ := sound
    have zero : n - m = 0 := by rw [size, count.2 xs found, Nat.sub_self]
    rw [zero]
    exact ⟨empty pages current, rfl, _, law.1 c⟩
  | tree q => exact ⟨empty pages current, sound, _, law.2.1 c q (n - m)⟩
  | child x => exact ⟨empty pages current, sound, _, (law.2.2.1 c x (n - m)).2⟩
  | leaf j buf space =>
    obtain ⟨config, src, _, op, merge, kept⟩ := sound
    subst c
    subst p
    have call := law.2.2.2.2.1 j.a d s j.xs base.1 base.2.1 base.2.2
      op.whereAt op.saved op.nonempty op.legal merge
    have run := call.2.2 e db buf current.2.1 current.2.2 space
    rw [count.2 _ op.whereAt] at kept
    rw [← kept]
    exact ⟨⟨run, Cascade.freshOnly space.1⟩, Cascade.written _ _ rfl,
      _, (call.2.1 j.single op.one).2.2⟩
  | branch b g space =>
    obtain ⟨fit, under⟩ := sound
    have call := law.2.2.2.2.2 c b base.1 fit under.1
    have run := call.2.2.2 e db g.p g.buf current.2.1 current.2.2 space (ordinary under)
    exact ⟨⟨run, Cascade.freshOnly space.1⟩, Cascade.written _ _ rfl,
      _, (call.2.1 under).2 g.p (n - m)⟩

end TreeFlow.RemovePath
