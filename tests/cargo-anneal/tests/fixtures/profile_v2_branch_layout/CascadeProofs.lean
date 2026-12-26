-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CascadeSpec
import CascadeHeld
import CascadeEdit

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

variable {c : Config} {d : Directory} {s : Store} {p : Page} {r u : Result}
  {ts : List Request} {a : Source} {right : Bool} {g h : Grant} {k : Bytes}
  {y : Child} {l : Lift.Layer} {b : Lift.Add}

theorem promote (packed : Lift.Packed b.l.c b.parts d s)
    (fit : Lift.Fits b.l.c b.parts) (split : b.split)
    (first : Lift.storage b.l.c d g (Lift.leftKeys b.parts))
    (second : Lift.storage b.l.c (PageLog.advance d (Lift.left b.parts g))
      h (Lift.rightKeys b.parts)) :
    Key b.l.c (middle b) ∧
    Lift.Keep b.l.c d s [Lift.left b.parts g, Lift.right b.parts h] := by
  obtain ⟨sep, get, run⟩ := packed.2.2 split
  have m := List.mem_of_getElem? get
  unfold middle
  rw [get]
  exact ⟨⟨fit.width sep m, fit.lengths sep m⟩, run g h first second⟩

theorem rebuild (law : Lift.Insert) (base : Lift.Base b.l d s)
    (keys : Keys b.a.ks) (roots : Rooted b.l.c d b.r)
    (yes : b.r.sibling = some (b.k, b.y)) (fit : Refit b d u ts) :
    Rejoined b.l b.r d s u ts := by
  have present := base.2.2.1
  have found := base.2.2.2.1
  have old : Held d b.l.p := ⟨_, found⟩
  obtain ⟨key, child⟩ := roots.2 _ _ yes
  obtain ⟨visit, _, _, size, packed, small, big⟩ :=
    law b d s base keys (valid present roots.1) (valid present child) key
  have same : b.sibling = b.r := by
    unfold Lift.Add.sibling
    rw [← yes]
  cases fit with
  | single no g space =>
    have run := (packed.2.1 no g space).2 _ _ found
    obtain ⟨_, _, _, call⟩ := small no g.p
    rw [same] at call
    have live := one (op := (Lift.single b.parts g).op) old space.1.1 rfl
    exact ⟨⟨run, live.1, single live.2 rfl rfl⟩, visit, rfl, rfl, _, call⟩
  | split split g h first second =>
    obtain ⟨key, keep⟩ := promote packed size split first second
    obtain ⟨sep, get, more⟩ := big split
    have mid : middle b = sep := by
      unfold middle
      rw [get]
      rfl
    obtain ⟨_, _, _, call⟩ := more g.p h.p
    rw [same, ← mid] at call
    have live := two (op := (Lift.left b.parts g).op)
      (op' := (Lift.right b.parts h).op) old first.1.1 second.1.1 rfl rfl
    exact ⟨⟨keep.2 _ _ found, live.1, both live.2.1 live.2.2 key rfl rfl rfl⟩,
      visit, rfl, rfl, _, call⟩

end TreeFlow.Cascade

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

variable {d : Directory} {s : Store} {p : Page} {r u : Result}
  {ts : List Request} {a : Source} {g : Grant} {k : Bytes} {y : Child}
  {l : Lift.Layer} {b : Lift.Add}

theorem copied (old : Held d l.p) (space : Lift.Copy l d g.p g.buf) (r : Result) :
    let ts := Lift.copiedSteps l r g.p
    Protect d ts [l.p] ∧ Held (final d ts) g.p := by
  have fresh := space.1.1
  refine ⟨?_, ?_⟩
  · intro p _ found off step m
    cases m with
    | head => exact different fresh found
    | tail _ m =>
      cases m with
      | head => exact different fresh found
      | tail _ m => exact self d _ _ p _ found off _ m
  · let start := PageLog.advance d ⟨g.p, .copyBranch l.p l.a.ps l.a.ks⟩
    have saved := written (op := Lift.edit l r) start g.p rfl
    exact saved.stays (Ne.symm (old.ne fresh))

theorem layerLaw (law : Lift.Law) : LayerLaw := by
  intro l r d s u ts base keys roots action
  have left := valid base.2.2.1 roots.1
  have old : Held d l.p := ⟨_, base.2.2.2.1⟩
  have next := fun no => law.1 l d s r base no left
  cases action with
  | same no eq =>
    obtain ⟨visit, _, keep, _⟩ := next no
    obtain ⟨call, run⟩ := keep eq
    exact ⟨⟨run, (fun _ _ _ _ _ m => nomatch m), single old rfl rfl⟩,
      visit, rfl, rfl, _, call⟩
  | inplace no ne =>
    obtain ⟨visit, _, _, patch⟩ := next no
    obtain ⟨call, run, _⟩ := patch ne
    have saved := written (op := Lift.edit l r) d l.p rfl
    exact ⟨⟨run, self _ _ _, single saved rfl rfl⟩, visit, rfl, rfl, _, call⟩
  | clone no ne g space =>
    obtain ⟨visit, _, _, patch⟩ := next no
    obtain ⟨call, run⟩ := (patch ne).2.2 g.p g.buf space
    have live := copied old space r
    exact ⟨⟨run, live.1, single live.2 rfl rfl⟩, visit, rfl, rfl, _, call⟩
  | rebuild k y yes fit =>
    exact rebuild (b := ⟨l, r, k, y⟩) law.2.2 base keys roots yes fit

end TreeFlow.Cascade

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

variable {d : Directory} {s : Store} {r : Result} {rs : List Request}
  {a : Source} {t : Tip} {g h : Grant} {k : Bytes}

theorem leafLaw (pages : PageLog.Law) (leaf : LeafCall.Law)
    (pack : Rebuild.Law) : LeafLaw := by
  intro t d s r rs support free present op choice
  have base : t.Start d s := ⟨support, free, present, op.whereAt, op.saved, op.input⟩
  have old := Tip.Start.held base
  obtain ⟨safe, pos, strict, slow, fast⟩ := Tip.checks leaf base op
  have kept := Tip.retains base op fast
  have build := fun h => pack t.a d s t.x t.kv t.l t.r base op.pairs op.gap rfl (slow h)
  cases choice with
  | fast start ok =>
    obtain ⟨run, call⟩ := Tip.fast (fast start ok)
    exact ⟨run, kept, rfl, safe, pos, strict, call⟩
  | copy hit no same g space =>
    obtain ⟨run, call⟩ := Tip.copy pages leaf base hit no same space
    exact ⟨run, kept, rfl, safe, pos, strict, call⟩
  | large absent early g space k key =>
    obtain ⟨run, prev, call⟩ := Tip.miss leaf base op absent space key _
      (.inl ⟨early, rfl⟩)
    exact ⟨run, kept, prev, safe, pos, strict, call⟩
  | append absent start no edge g space k key =>
    obtain ⟨run, prev, call⟩ := Tip.miss leaf base op absent space key _
      (.inr ⟨start absent, no, edge, rfl⟩)
    exact ⟨run, kept, prev, safe, pos, strict, call⟩
  | single why small g space =>
    obtain ⟨_, call, run⟩ := (build why).2.2.1 small g space
    have live := one (op := (g.make t.rows).op) old space.1.1 rfl
    exact ⟨⟨run, live.1, single live.2 rfl rfl⟩, kept, rfl, safe, pos, strict, _, call⟩
  | both why split g h first second k key =>
    obtain ⟨_, _, call, run⟩ := (build why).2.2.2 split g h first second
    have live := two (op := (g.make t.left).op) (op' := (h.make t.rightRows).op)
      old first.1.1 second.1.1 rfl rfl
    exact ⟨⟨run, live.1, both live.2.1 live.2.2 key rfl rfl rfl⟩, kept, rfl, safe, pos,
      strict, _, call k⟩

end TreeFlow.Cascade

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

variable {d : Directory} {s : Store} {p q : Page} {r u : Result}
  {rs ts : List Request} {cells : List Page} {a : Source} {right : Bool}
  {t : Tip} {l : Lift.Layer}

theorem protectApp (first : Protect d rs cells)
    (last : Protect (final d rs) ts [p]) : Protect d (rs ++ ts) (p :: cells) := by
  intro q nd found off
  have same := first q nd found (fun m => off (.tail _ m))
  have ne : q ∉ [p] := by
    intro m
    cases List.eq_of_mem_singleton m
    exact off (.head _)
  exact SpliceRun.untouched same (last q nd ((SpliceRun.preserved same).trans found) ne)

theorem pathLaw (pages : PageLog.Law) (tip : LeafLaw) (step : LayerLaw) :
    PathLaw := by
  intro d s a right r rs ids support free present plan
  induction plan with
  | tip t base choice =>
    have proved := tip t d s _ _ support free present base choice
    exact ⟨proved.1, .tip t base proved⟩
  | @step l r rs ids u ts openPage lower outside action ih =>
    obtain ⟨child, call⟩ := ih support present
    have same := child.2.1 _ _ openPage.whereAt outside
    obtain ⟨db, done⟩ := SpliceRun.next child.1
    have kept := SpliceRun.unchanged done same
    have base : Lift.Base l (final d rs) db :=
      ⟨support, done.2.2.2, done.2.2.1, kept.2.trans openPage.whereAt,
        kept.1.trans openPage.saved, openPage.child⟩
    have upper := step l r _ _ _ _ base openPage.keys child.2.2 action
    refine ⟨⟨verified pages support free present
      (SpliceRun.combine child.1.1 upper.1.1.1),
      protectApp child.2.1 upper.1.2.1, ?_⟩,
      .step l openPage call same done.2.1 upper⟩
    rw [SpliceRun.finalApp]
    exact upper.1.2.2

end TreeFlow.Cascade

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

variable {c : Config} {d : Directory} {s : Store} {p q : Page} {r : Result}
  {rs ts : List Request} {a : Source} {g : Grant} {k : Bytes} {y : Child}

theorem length {n : Nat} (count : n < 2 ^ 64)
    (room : r.old = none → n + 1 < 2 ^ 64) : r.length n < 2 ^ 64 := by
  unfold Result.length
  cases e : r.old with
  | none => exact room e
  | some _ => exact count

theorem insert (pages : PageLog.Law) (grow : Grow.Law) (driver : Driver.Law)
    (path : PathLaw) : InsertLaw := by
  intro d s a n r rs ids x ts support free present counted plan root
  have limit := counted.bound present
  have count := Nat.lt_trans limit (by decide : 2^56 < 2^64)
  have room : r.old = none → n + 1 < 2 ^ 64 := fun _ =>
    Nat.lt_of_le_of_lt limit (by decide : 2^56 < 2^64)
  obtain ⟨child, call⟩ := path d s a true r rs ids support free present plan
  have next := fun p => grow.2.2 { a with n := n } r p room
  have write := driver.2.2.1 a.c a.k a.v r.saved r.inserted
  cases root with
  | keep =>
    rw [List.append_nil]
    exact ⟨call, child.1, child.2.1, child.2.2.1, length count room, next _, write⟩
  | grow k y both g space =>
    obtain ⟨db, step⟩ := SpliceRun.next child.1
    have current := step.2.2.1
    obtain ⟨key, live⟩ := child.2.2.2 k y both
    have run := (grow.2.1 a.c (final d rs) db r.left k y g.p g.buf support
      step.2.2.2 current (valid current child.2.2.1) key (valid current live) space).2
    refine ⟨call, verified pages support free present (SpliceRun.combine child.1.1 run.1),
      ?_, ?_, length count room, next _, write⟩
    · intro p nd found off
      have old := child.2.1 p nd found off
      have kept := (SpliceRun.preserved old).trans found
      exact SpliceRun.untouched old (freshOnly space.1 p nd kept off)
    · rw [SpliceRun.finalApp]
      exact written _ _ rfl

theorem empty (grow : Grow.Law) (driver : Driver.Law) : EmptyLaw := by
  intro c d s q buf k v support free present input space
  obtain ⟨run, _, call⟩ := grow.1 c d s q buf k v support free present input space
  exact ⟨run, freshOnly space.1, written _ _ rfl, call, driver.2.2.1 _ _ _ _ _⟩

theorem law (pages : PageLog.Law) (grow : Grow.Law) (driver : Driver.Law)
    (leaf : LeafCall.Law) (pack : Rebuild.Law) (lift : Lift.Law) : Law :=
  ⟨empty grow driver, insert pages grow driver
    (pathLaw pages (leafLaw pages leaf pack) (layerLaw lift))⟩

end TreeFlow.Cascade
