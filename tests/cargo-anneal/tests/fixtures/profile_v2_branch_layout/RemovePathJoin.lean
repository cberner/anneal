-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemovePathParentSpec
import CascadeHeld
import SpliceAlive
import Neighbors

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d : Directory} {s : Store} {p : Page} {n : Nat}
  {ids : List Page} {j : Job} {r : Reply}

theorem returned (r : Reply) : Driver.Returned r.arg := by
  cases r
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem leafLaw (cut : Cut.Law) (delete : DeleteLaw) : LeafLaw := by
  intro j d s base op
  obtain ⟨support, free, present⟩ := base
  have ok := cut j.a d s j.xs support free present op.whereAt op.saved
    op.nonempty op.legal
  have plan := delete j.a.c d s j.a.p j.xs j.a.page j.a.ids j.single
    support free present op.whereAt op.saved op.nonempty op.legal op.one
  have count := (LeafEdit.positions (present _ _ op.whereAt) op.saved).1
  have bound : j.n ≤ j.xs.length := by
    rw [← count]
    exact plan.1
  have run := ok.2.2.2.2.2.2 j.single j.allow j.own j.buffer op.one op.space
  refine ⟨ok.1, ok.2.1, ?_, bound, run, ?_⟩
  · unfold Job.reply Cut.completed
    cases j.a.choice
    · rfl
    · rfl
    · cases Cut.fast j.allow j.own .rebuild <;> rfl
  unfold Job.reply Job.requests
  cases eq : j.a.choice with
  | delete =>
    exact ⟨Cascade.self _ _ _, j.xs, op.whereAt, plan.2.2.2.2.2.1.mp eq⟩
  | merge =>
    refine ⟨Cascade.self _ _ _, rfl, rfl, rfl, op, eq, ?_⟩
    rw [← count]
    rfl
  | rebuild =>
    unfold Cut.requests
    cases fast : Cut.fast j.allow j.own .rebuild with
    | true => exact ⟨Cascade.self _ _ _, Cascade.written _ _ rfl⟩
    | false =>
      have space := op.space eq (by rw [eq]; exact fast)
      have held : Held d j.a.p := ⟨_, op.whereAt⟩
      exact Cascade.one (op := .buildLeaf j.buffer (j.a.survivorsOf j.xs))
        held space.1 rfl

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d : Directory} {s db : Store} {p q : Page} {nd : Node}
  {m : Nat} {rs ts : List Request} {ids : List Page} {r : Reply} {h : Grant}

theorem empty (pages : PageLog.Law) (base : Inputs c d s) :
    Produced c d s [] :=
  ⟨verified pages base.1 base.2.1 base.2.2 trivial,
    fun _ _ _ _ _ m => nomatch m⟩

theorem unchanged (keep : Protect d rs ids) (h : Held d p) (off : p ∉ ids) :
    Held (final d rs) p := by
  obtain ⟨nd, found⟩ := h
  exact ⟨_, (SpliceRun.preserved (keep _ _ found off)).trans found⟩

theorem stays (keep : Protect d rs []) (h : Held d p) : Held (final d rs) p :=
  unchanged keep h (fun m => nomatch m)

theorem outside (live : ∀ q, q ∈ ids → Held d q) (fresh : Fresh d p) :
    p ∉ ids :=
  fun m => (live p m).ne fresh rfl

theorem next (base : Inputs c d s) (ok : Verified c d s rs) :
    ∃ db, PageLog.execute c s rs = some db ∧ Inputs c (final d rs) db := by
  obtain ⟨db, step⟩ := SpliceRun.next ok
  exact ⟨db, step.2.1, base.1, step.2.2.2, step.2.2.1⟩

theorem combine (pages : PageLog.Law) (base : Inputs c d s)
    (build : Produced c d s rs) (finish : Changed c (final d rs) db ts ids r) :
    Changed c d s (rs ++ ts) ids r := by
  refine ⟨verified pages base.1 base.2.1 base.2.2
    (SpliceRun.combine build.1.1 finish.1.1), ?_, ?_⟩
  · intro p nd found off
    have same := build.2 p nd found (fun m => nomatch m)
    exact SpliceRun.untouched same
      (finish.2.1 p nd ((SpliceRun.preserved same).trans found) off)
  · rw [SpliceRun.finalApp]
    exact finish.2.2

theorem release (pages : PageLog.Law) (base : Inputs c d s)
    (ok : Produced c d s rs) (live : ∀ q, q ∈ ids → Held d q)
    (distinct : ids.Nodup) :
    Verified c d s (rs ++ releases ids) ∧ Protect d (rs ++ releases ids) ids := by
  have after : SpliceRun.Held (final d rs) ids :=
    fun q m => stays ok.2 (live q m)
  exact ⟨verified pages base.1 base.2.1 base.2.2
    (SpliceRun.combine ok.1.1 (SpliceRun.retiring after distinct)),
    fun p _ found off => SpliceRun.untouched
      (ok.2 p _ found (fun m => nomatch m)) (SpliceRun.notReleased off)⟩

theorem Remains.live (h : Remains d ids q) :
    Held (final d (releases ids)) q := by
  obtain ⟨nd, found⟩ := h.1
  exact ⟨nd, (SpliceRun.preserved (SpliceRun.notReleased h.2)).trans found⟩

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d : Directory} {s : Store} {p : Page} {rs : List Request}
  {r : Reply} {g : Grant} {x y : Child} {b : Parts}

theorem finalLaw (pages : PageLog.Law) : FinalLaw := by
  intro c d s b ps r rs base fit live distinct held action
  have retire := release pages base (empty pages base) live distinct
  cases action with
  | child x only =>
    have none : b.keys = [] := by
      have eq := fit.1.count
      rw [only, List.length_singleton] at eq
      exact List.length_eq_zero_iff.mp (Nat.succ.inj eq.symm)
    obtain ⟨y, single, call⟩ := fit.2.1 none
    have same : x = y := List.head_eq_of_cons_eq (only.symm.trans single)
    subst y
    exact ⟨call, retire.1, retire.2, fun _ _ _ _ => (held x only).live⟩
  | save under =>
    exact ⟨(fit.2.2 under.1).2.1 under, retire.1, retire.2,
      fun _ _ _ _ => ⟨fit.1, under⟩⟩
  | build more large g space =>
    obtain ⟨_, _, full, run⟩ := fit.2.2 more
    have ok : Produced c d s [Lift.single b g] :=
      ⟨(run d s g base.2.1 base.2.2 space).1, Cascade.freshOnly space.1.1⟩
    have stored := release pages base ok live distinct
    have kept : Remains (PageLog.advance d (Lift.single b g)) ps g.p :=
      ⟨Cascade.written _ _ rfl, outside live space.1.1⟩
    exact ⟨full large g.p, stored.1, stored.2, fun _ _ _ _ => kept.live⟩

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d e : Directory} {s db : Store} {p q : Page} {m : Nat}
  {rs : List Request} {ids : List Page} {h : Grant} {w : Parent}

theorem neighbor (w : Parent) : w.neighbor ≠ w.i := by
  unfold Parent.neighbor
  by_cases zero : w.i = 0
  · rw [zero]
    decide
  rw [ite_eq_right zero]
  exact Nat.ne_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero zero) (by decide))

theorem current (pages : PageLog.Law) (support : Supported w.c)
    (frame : Frame w d s p ids) (step : SpliceRun.Step w.c d s rs db)
    (keep : Protect d rs ids) : Current w d s (final d rs) db p := by
  have same := SpliceRun.unchanged step (keep _ _ frame.whereAt frame.off)
  have live : w.Live (final d rs) db := ⟨support, step.2.2.2, step.2.2.1,
    same.2.trans frame.whereAt, same.1.trans frame.saved,
    (List.getElem?_eq_some_iff.mp frame.child).1, frame.keys⟩
  have adjacent := Repair.adjacent (Repair.valid pages live)
  have get := (adjacent.reads.1 _ adjacent.peer).1
  obtain ⟨h, ne, off⟩ := frame.other _ _ (neighbor w) get
  have ok := unchanged keep h off
  obtain ⟨_, found⟩ := h
  have other := SpliceRun.unchanged step (keep _ _ found off)
  refine ⟨live, frame.child, ?_, ⟨other.2, other.1⟩, ok, ne⟩
  intro i q diff hit
  obtain ⟨held, apart, away⟩ := frame.other i q diff hit
  exact ⟨unchanged keep held away, apart, fun m => nomatch m⟩

namespace Current

theorem inputs (h : Current w d s e db p) : Inputs w.c e db :=
  ⟨h.parent.1, h.parent.2.1, h.parent.2.2.1⟩

theorem held (h : Current w d s e db p) : Held e w.parent :=
  ⟨_, h.parent.2.2.2.1⟩

theorem live (h : Current w d s e db p) : ∀ q, q ∈ replaced w → Held e q := by
  intro q m
  cases m with
  | head => exact h.peerHeld
  | tail _ m =>
    cases List.eq_of_mem_singleton m
    exact h.held

theorem distinct (h : Current w d s e db p) : (replaced w).Nodup :=
  .cons (fun _ m => (List.eq_of_mem_singleton m).symm ▸ h.apart)
    (.cons (fun _ m => nomatch m) .nil)

end Current

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d : Directory} {s : Store} {p q : Page} {nd : Node}
  {m : Nat} {rs : List Request} {r : Reply} {g h : Grant} {k : Bytes}
  {x : Child} {b : Parts} {z : Joined} {xs : List Entry} {l : Leaves}

variable {op op' : Op} {test : Prop}

theorem builtOne (base : Inputs c d s)
    (run : Verified c d s [⟨p, op⟩]) (fresh : Fresh d p)
    (out : expected op = some nd) (small : ¬test) :
    Built c d s test (.one p) [⟨p, op⟩] := by
  obtain ⟨_, _, inputs⟩ := next base run
  have h := Cascade.written d p out
  refine ⟨⟨run, Cascade.freshOnly fresh⟩, small, Cascade.valid inputs.2.2 h, ?_⟩
  intro x m
  change x ∈ [(p, stale)] at m
  cases List.eq_of_mem_singleton m
  exact ⟨h, fun _ old => Ne.symm (old.ne fresh)⟩

theorem builtTwo {nd' : Node} (base : Inputs c d s)
    (run : Verified c d s [⟨p, op⟩, ⟨q, op'⟩]) (first : Fresh d p)
    (second : Fresh (PageLog.advance d ⟨p, op⟩) q)
    (out : expected op = some nd) (out' : expected op' = some nd')
    (key : Key c k) (large : test) :
    Built c d s test (.two p k q) [⟨p, op⟩, ⟨q, op'⟩] := by
  obtain ⟨_, _, inputs⟩ := next base run
  have h := Cascade.written d p out
  have l := h.stays (step := ⟨q, op'⟩) (h.ne second)
  have r := Cascade.written (PageLog.advance d ⟨p, op⟩) q out'
  refine ⟨⟨run, Cascade.add first (Cascade.freshOnly second)⟩, large,
    ⟨Cascade.valid inputs.2.2 l, key, Cascade.valid inputs.2.2 r⟩, ?_⟩
  intro x m
  change x ∈ [(p, stale), (q, stale)] at m
  cases m with
  | head => exact ⟨l, fun _ old => Ne.symm (old.ne first)⟩
  | tail _ m =>
    cases List.eq_of_mem_singleton m
    refine ⟨r, ?_⟩
    intro t old
    have kept := old.stays (step := ⟨p, op⟩) (old.ne first)
    exact Ne.symm (kept.ne second)

theorem packLaw : PackLaw := by
  constructor
  · intro c d s b z rs base fit pack grants
    cases grants with
    | one small g space =>
      exact builtOne base (pack.2.1 small g space).1 space.1.1 rfl small
    | two large g h first second =>
      obtain ⟨k, get, run⟩ := pack.2.2 large
      have m := List.mem_of_getElem? get
      have key : Key c (middle b) := by
        unfold middle
        rw [get]
        exact ⟨fit.width _ m, fit.lengths _ m⟩
      exact builtTwo base (run g h first second).1 first.1.1 second.1.1
        rfl rfl key large
  · intro c d s xs z rs base pack grants
    cases grants with
    | one small g space =>
      exact builtOne base (pack.2.1 small g space).1.1 space.1.1 rfl small
    | two large g h first second k key =>
      have run := ((pack.2.2 large).2.2.2 g h first second).1.1
      exact builtTwo base run first.1.1 second.1.1 rfl rfl key large

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {d e : Directory} {s db : Store} {p q : Page} {m : Nat}
  {rs ts : List Request} {ids : List Page} {j : Job} {u : Reply} {h : Grant}
  {x y : Child} {z : Joined} {w : Parent} {a : Pair}

theorem onlyJoined (eq : (w.rebuilt z).nodes = [x]) : x ∈ z.nodes := by
  have nonempty : ∃ y, y ∈ z.nodes := by
    cases z
    · exact ⟨_, .head _⟩
    · exact ⟨_, .head _⟩
  obtain ⟨y, m⟩ := nonempty
  have kept : y ∈ (w.rebuilt z).nodes :=
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inr m)))
  rw [eq] at kept
  exact List.eq_of_mem_singleton kept ▸ m

theorem joinLaw (pages : PageLog.Law) (finish : FinalLaw) : JoinLaw := by
  intro w d s z test rs u ts base live distinct built changed action
  obtain ⟨db, _, inputs⟩ := next base built.1.1
  have hold : ∀ x, (w.rebuilt z).nodes = [x] →
      Remains (final d rs) (replaced w) x.1 := by
    intro x eq
    obtain ⟨yes, new⟩ := built.2.2.2 _ (onlyJoined eq)
    exact ⟨yes, fun m => new _ (live _ m) rfl⟩
  obtain ⟨call, done⟩ := finish _ _ _ _ _ _ _ inputs changed.2
    (fun p m => stays built.1.2 (live p m)) distinct hold action
  exact ⟨call, combine pages base built.1 done⟩

theorem offIndex {ps : List Page} {i : Nat}
    (other : ∀ j q, i + j ≠ w.i → ps[j]? = some q → Remains d ids q)
    (m : x ∈ exceptAt w.skip w.i i ps) : Remains d ids x.1 := by
  induction ps generalizing i with
  | nil => cases m
  | cons p ps ih =>
    have rest : ∀ j q, i + 1 + j ≠ w.i → ps[j]? = some q →
        Remains d ids q := by
      intro j q ne get
      apply other (j+1) q
      · rw [Nat.add_right_comm] at ne
        exact ne
      · exact get
    rw [exceptAt] at m
    by_cases eq : i = w.i
    · rw [ite_eq_left eq] at m
      exact ih rest m
    rw [ite_eq_right eq] at m
    cases m with
    | head => exact other 0 p eq rfl
    | tail _ m => exact ih rest m

theorem onlyOther (cur : Current w d s e db p) (eq : w.without.nodes = [x]) :
    Remains e [w.parent] x.1 := by
  have mem : x ∈ w.without.nodes := by rw [eq]; exact .head _
  refine offIndex (i := 0) (ps := w.a.ps) ?_ mem
  intro i q ne get
  rw [Nat.zero_add] at ne
  obtain ⟨h, diff, _⟩ := cur.others i q ne get
  exact ⟨h, fun m => diff (List.eq_of_mem_singleton m)⟩

end TreeFlow.RemovePath
