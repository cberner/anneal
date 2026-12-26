-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PruneSpec
import PruneAvoid
import RemovePathRoot

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d e : Directory} {s db : Store} {p q : Page} {w : Work}
  {a : Parent} {r u : Reply} {rs ts : List Request} {ids ps : List Page}
  {hs : List Driver.Hop} {h : Grant}

theorem apart (pages : PageLog.Law) (frame : Frame a d s p ids)
    (cur : Current a d s e db p)
    (act : Action a p d s e r u ts ps) (m : q ∈ ids) : q ∉ ps := by
  have first : q ≠ a.parent := fun eq => frame.off (eq ▸ m)
  have adj := Repair.adjacent (Repair.valid pages cur.parent)
  have old := frame.other _ _ (neighbor a) (adj.reads.1 _ adj.peer).1
  have second : q ≠ peer a := fun eq => old.2.2 (show peer a ∈ ids from eq ▸ m)
  have single : q ∉ [a.parent] := fun h => first (List.eq_of_mem_singleton h)
  have both : q ∉ replaced a := fun h => (List.mem_cons.mp h).elim second single
  cases act with
  | simple => exact single
  | inner => exact both
  | near _ _ _ _ _ act =>
    cases act with
    | spare => exact single
    | merge => exact both

theorem safeAfter (frame : Frame a d s p ids)
    (prior : ∀ q, q ∈ w.retire → q ∈ ids ∧ Held d q ∧ Untouched rs q)
    (before : Safe w (final d rs) hs r)
    (action : Action a p d s (final d rs) r u ts ps)
    (run : Changed w.c (final d rs) db ts ps u) :
    Safe w (final d (rs ++ ts)) (hs ++ [save a u]) u := by
  have live : SpliceRun.Held (final d rs) w.retire := by
    intro q m
    obtain ⟨_, ⟨_, found⟩, same⟩ := prior q m
    exact ⟨_, (SpliceRun.preserved same).trans found⟩
  rw [SpliceRun.finalApp]
  exact ⟨avoidStep frame (fun _ m => (prior _ m).1) live before action,
    (fun eq => False.elim (notEmpty p run eq)), fun _ => run.2.2⟩

theorem stillHeld (pages : PageLog.Law) (frame : Frame a d s p ids)
    (cur : Current a d s (final d rs) db p)
    (prior : ∀ q, q ∈ w.retire → q ∈ ids ∧ Held d q ∧ Untouched rs q)
    (action : Action a p d s (final d rs) r u ts ps)
    (keep : Protect (final d rs) ts ps) :
    ∀ q, q ∈ w.retire → q ∈ ids ++ ps ∧ Held d q ∧ Untouched (rs ++ ts) q := by
  intro q m
  obtain ⟨old, ⟨nd, found⟩, same⟩ := prior q m
  have retained := keep q nd ((SpliceRun.preserved same).trans found)
    (apart pages frame cur action old)
  exact ⟨List.mem_append.mpr (.inl old), ⟨nd, found⟩, SpliceRun.untouched same retained⟩

end TreeFlow.Prune

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d : Directory} {s db : Store} {p q : Page} {w : Work}
  {a : Parent} {r u : Reply} {rs ts : List Request} {ids ps : List Page}
  {hs : List Driver.Hop} {h : Grant}

theorem count {ks : List Bytes} (src : Source w d s)
    (found : d p = some (.branch ps ks)) : Count d p w.count := by
  refine ⟨src.count, ?_⟩
  intro xs leaf
  rw [found] at leaf
  cases leaf

theorem protect (first : Protect d rs ids) (last : Protect (final d rs) ts ps) :
    Protect d (rs ++ ts) (ids ++ ps) := by
  intro q nd found off
  have same := first _ _ found (fun m => off (List.mem_append.mpr (.inl m)))
  exact SpliceRun.untouched same
    (last _ _ ((SpliceRun.preserved same).trans found)
      (fun m => off (List.mem_append.mpr (.inr m))))

theorem walkLaw (pages : PageLog.Law) (start : StartLaw) (apply : ActionLaw) :
    WalkLaw := by
  intro w d s p hs r rs ids src plan
  induction plan with
  | @start r rs made =>
    obtain ⟨held, distinct, removed, first⟩ := start w d s r rs src made
    have keep := first.2.1.2
    refine ⟨.start first, first.2.1.1, (fun _ _ h _ => keep _ _ h (fun m => nomatch m)),
      first.2.2, ?_, distinct, removed, count src src.inputs.valid.2.2.2.1, _, first.1, rfl⟩
    intro p m
    obtain ⟨_, found⟩ := held p m
    exact ⟨m, held p m, keep _ _ found (fun m => nomatch m)⟩
  | @step a p hs r rs ids u ts ps config frame lower action ih =>
    obtain ⟨walk, verifiedBefore, keep, safe, prior, distinct, removed, _, first,
      ran, _⟩ := ih
    have base : Inputs a.c d s := config.symm ▸ initial src
    have ok : Verified a.c d s rs := config.symm ▸ verifiedBefore
    obtain ⟨db, step⟩ := SpliceRun.next ok
    have cur := current pages base.1 frame step keep
    have sound : r ≠ .empty → Sound a.c d s 0 p (final d rs) r :=
      fun ne => config.symm ▸ safe.2.2 ne d s 0 p
    have upper := apply a p d s _ db 0 r u ts ps base cur sound action
    have changed : Changed w.c (final d rs) db ts ps u := config ▸ upper.2
    have orig := initial src
    exact ⟨.step a config frame walk step.2.1 cur upper, verified pages orig.1
      orig.2.1 orig.2.2 (SpliceRun.combine verifiedBefore.1 changed.1.1),
      protect keep changed.2.1, safeAfter frame prior safe action changed,
      stillHeld pages frame cur prior action changed.2.1, distinct, removed,
      count src frame.whereAt, first, ran, RemovePath.last _ _⟩

end TreeFlow.Prune

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d e : Directory} {s db : Store} {p : Page} {w : Work}
  {r : Reply} {x : Child} {rs ts : List Request} {ids : List Page} {n : Nat}

variable {root : Option Child}

theorem casesEmpty (r : Reply) : r = .empty ∨ r ≠ .empty := by
  cases r with
  | empty => exact .inl rfl
  | tree | leaf | branch | child => exact .inr (fun eq => nomatch eq)

theorem installed (pages : PageLog.Law) (finish : Finish.Law)
    (src : Source w d s) (done : Done w d s w.root w.above r rs ids)
    (inputs : Inputs w.c (final d rs) db)
    (install : Install w.c (final d rs) r root ts) :
    Placed w.c (final d rs) db (w.count - w.removed) r root ts := by
  obtain ⟨_, _, _, safe, _, _, removed, count, _⟩ := done
  cases casesEmpty r with
  | inl eq =>
    subst r
    obtain ⟨noFrames, none⟩ := safe.2.1 rfl
    have zero : w.count - w.removed = 0 := by
      rw [src.total noFrames, removed none, Nat.sub_self]
    cases install
    rw [zero]
    exact ⟨empty pages inputs, rfl, _, finish.1 _⟩
  | inr eq =>
    exact rootLaw pages finish _ _ _ _ _ _ _ _ _ _ _ (initial src) count inputs
      (safe.2.2 eq _ _ _ _) install

theorem remains (live : SpliceRun.Held e ids) (avoid : Avoid ids r)
    (install : Install c e r root ts) (atRoot : AtRoot (final e ts) n root) :
    AtRoot (final (final e ts) (releases ids)) n root := by
  cases install with
  | empty => exact atRoot
  | child x => exact Remains.live ⟨atRoot, avoid⟩
  | tree p => exact Remains.live ⟨atRoot, avoid⟩
  | leaf _ _ space => exact Remains.live ⟨atRoot, SpliceRun.avoid space.1 live⟩
  | branch _ _ space => exact Remains.live ⟨atRoot, SpliceRun.avoid space.1 live⟩

end TreeFlow.Prune

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

variable {d : Directory} {s db : Store} {q : Page} {w : Work} {r : Reply}
  {rs ts : List Request} {ids : List Page}

theorem law (pages : PageLog.Law) (window : Window.Law)
    (replace : Packing.ReplacementLaw) (repair : Repair.Law)
    (finish : Finish.Law) : Law := by
  intro w d s r rs ids root ts src plan install
  have base := initial src
  have path := walkLaw pages (startLaw pages window replace) (actionLaw pages repair)
    w d s _ _ r rs ids src plan
  have count := Nat.le_trans (Nat.le_add_left w.removed w.rows.length)
    (Nat.le_trans (Nat.le_of_eq src.inputs.amount) src.inputs.bound)
  obtain ⟨db, _, inputs⟩ := next base path.2.1
  obtain ⟨placed, live, call⟩ := installed pages finish src path inputs install
  refine ⟨path, count, call, ?_⟩
  obtain ⟨_, run, keep, safe, prior, distinct, _⟩ := path
  have held : SpliceRun.Held (final d rs) w.retire := by
    intro q m
    obtain ⟨_, ⟨_, found⟩, same⟩ := prior q m
    exact ⟨_, (SpliceRun.preserved same).trans found⟩
  have tail := release pages inputs placed held distinct
  refine ⟨verified pages base.1 base.2.1 base.2.2
    (SpliceRun.combine run.1 tail.1.1), ?_, ?_⟩
  · intro q nd found off
    have same := keep _ _ found off
    have notYet : q ∉ w.retire := fun m => off (prior q m).1
    exact SpliceRun.untouched same
      (tail.2 q nd ((SpliceRun.preserved same).trans found) notYet)
  · rw [SpliceRun.finalApp, SpliceRun.finalApp]
    exact remains held safe.1 install live

end TreeFlow.Prune
