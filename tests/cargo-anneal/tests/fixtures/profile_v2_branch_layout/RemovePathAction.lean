-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemovePathPlanSpec
import RemovePathJoin
import JoinedFit

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d e : Directory} {s db : Store} {p q : Page} {m : Nat}
  {rs ts : List Request} {u : Reply} {x : Child} {xs : List Entry} {l : Leaves}

theorem twoChildren (adj : l.p.Adjacent) : 2 ≤ l.exchanged.nodes.length := by
  unfold Leaves.exchanged
  dsimp only
  rw [List.length_set, Repair.intervalSize]
  exact adj.valid.2.2.1

theorem spare {buf : Bytes}
    (pages : PageLog.Law) (finish : FinalLaw)
    (cur : Current l.p d s e db p) (adj : l.p.Adjacent)
    (alone : l.Isolated e db xs)
    (space : Storage l.c e l.q buf (keyStart l.c l.cut.kept + l.cut.bytes))
    (action : Finalize l.c (PageLog.advance e
      ⟨l.q, .buildLeaf buf (l.cut.survivorsOf xs)⟩) l.exchanged u ts) :
    Changed l.c e db
      (⟨l.q, .buildLeaf buf (l.cut.survivorsOf xs)⟩ :: (ts ++ releases [l.p.parent]))
      [l.p.parent] u := by
  let rs := [Request.mk l.q (.buildLeaf buf (l.cut.survivorsOf xs))]
  obtain ⟨run, fit⟩ := alone.2 buf space
  have built : Produced l.c e db rs := ⟨run, Cascade.freshOnly space.1⟩
  obtain ⟨out, _, base⟩ := next cur.inputs run
  have live : ∀ q, q ∈ [l.p.parent] → Held (final e rs) q :=
    fun _ m => (List.eq_of_mem_singleton m).symm ▸ stays built.2 cur.held
  have distinct : [l.p.parent].Nodup := .cons (fun _ m => nomatch m) .nil
  have done := finish _ _ _ _ _ _ _ base fit live distinct (by
    intro x eq
    have size := twoChildren (l := l) adj
    rw [eq] at size
    exact False.elim (Nat.not_succ_le_self 1 size)) action
  exact combine pages cur.inputs built done.2

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d e : Directory} {s db : Store} {p q : Page} {m : Nat}
  {ts : List Request} {ids : List Page} {j : Job} {u : Reply}
  {xs ys : List Entry} {w : Parent} {a : Pair} {l : Leaves}

theorem old {page : Bytes} (base : Inputs w.c d s)
    (cur : Current w d s e db p) (sound : Sound w.c d s m p e (.leaf j)) :
    (neighbors w j page).Saved d s j.xs := by
  obtain ⟨config, src, _, op, choice, _⟩ := sound
  have number : w.number w.i = j.a.p := by
    unfold Parent.number
    rw [cur.child]
    exact src.symm
  have cut : (neighbors w j page).cut = j.a := by
    change Cut.mk w.c (w.number w.i) j.a.page j.a.ids j.a.q = j.a
    rw [← config, number]
  refine ⟨base.2.1, base.2.2, ?_, ?_, op.nonempty, op.legal, op.one, ?_⟩
  · change d (w.number w.i) = some (.leaf j.xs)
    rw [number]
    exact op.whereAt
  · change s (w.number w.i) = some j.a.page
    rw [number]
    exact op.saved
  · rw [cut]
    exact choice

theorem applyNear {page : Bytes} (es : List Event)
    (sel : (neighbors w j page).sel = j.sel)
    (call : (neighbors w j page).m.run u.arg es) : Apply w (.leaf j) u := by
  change Trace body_0 (w.source (pendingLeaf j.a.page (neighbors w j page).sel))
    es (success u.arg) at call
  rw [sel] at call
  exact ⟨_, call⟩

theorem nearLaw (pages : PageLog.Law) (law : Repair.NearLaw) (pack : PackLaw)
    (finish : FinalLaw) (join : JoinLaw) : NearLaw := by
  intro w j page ys d s e db m p u ts ps base cur found saved sound action
  let l := neighbors w j page
  have prior := old (page := page) base cur sound
  have current : l.Available e db ys :=
    ⟨cur.parent, cur.peerSaved.1.trans found, cur.peerSaved.2.trans saved⟩
  obtain ⟨adj, _, _, sel, _, _, _, special, general⟩ :=
    law l d s j.xs e db ys prior current
  cases action with
  | spare large buf space action =>
    have alone := special large
    exact ⟨applyNear _ sel (alone.1 u.arg), spare pages finish cur adj alone space action⟩
  | merge small first second order grants action =>
    obtain ⟨_, _, packed, run⟩ := general small first second order
    have built := pack.2 _ _ _ _ _ _ cur.inputs packed grants
    obtain ⟨call, changed⟩ := run _ built.2.1
    have done := join w _ _ _ _ _ _ _ cur.inputs cur.live cur.distinct built
      (changed built.2.2.1) action
    exact ⟨applyNear _ sel (call u.arg), done.2⟩

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {d e : Directory} {s db : Store} {p q : Page} {m : Nat}
  {ts : List Request} {r u : Reply} {g h : Grant} {w : Parent} {a : Pair}

theorem redirected {a : Redirect} {own : Bool} {old : Bytes}
    (live : Held e a.a.p) (space : copied a e own old) :
    Protect e (updates a own old) [a.a.p] ∧
      Held (final e (updates a own old)) (a.returned own) := by
  unfold updates Redirect.returned Redirect.requests Redirect.copied
  cases eq : a.same with
  | true => exact ⟨(fun _ _ _ _ _ m => nomatch m), live⟩
  | false =>
    cases own with
    | true => exact ⟨Cascade.self _ _ _, Cascade.written _ _ rfl⟩
    | false =>
      have h := space (by rw [Redirect.copied, eq]; rfl)
      exact Cascade.one (op := .buildBranch old (a.a.ps.set a.i a.child)
        a.a.ks a.sums) live h.1 rfl

theorem localLaw (law : Repair.Law) (finish : FinalLaw) : LocalLaw := by
  intro w d s e db m p r u ts cur sound action
  have base := cur.inputs
  cases action with
  | redirect q g own space =>
    have ok := Cascade.valid base.2.2 (show Held e q from sound (fun eq => nomatch eq))
    obtain ⟨call, _, run⟩ := law.1 (patch w p q g) e db own g.buf base.1 base.2.1
      base.2.2 cur.parent.2.2.2.1 cur.parent.2.2.2.2.1 cur.child ok space
    have held := redirected cur.held space
    exact ⟨⟨_, call⟩, run, held.1, fun _ _ _ _ => held.2⟩
  | drop action =>
    obtain ⟨_, _, fit, call, _⟩ := law.2.1 w e db cur.parent
    have live : ∀ q, q ∈ [w.parent] → Held e q :=
      fun _ inside => (List.eq_of_mem_singleton inside).symm ▸ cur.held
    have unique : [w.parent].Nodup := .cons (fun _ m => nomatch m) .nil
    have done := finish _ _ _ _ _ _ _ base fit live unique (fun _ => onlyOther cur) action
    exact ⟨⟨_, call u.arg⟩, done.2⟩

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d e : Directory} {s db : Store} {p : Page} {m : Nat}
  {rs ts : List Request} {r u : Reply} {x : Child} {b : Parts} {z : Joined}
  {a : Pair}

theorem nested {job : Merge} {events : List Event}
    (pack : PackLaw) (finish : JoinLaw) (cur : Current a.p d s e db p)
    (ready : a.Ready e db b) (choices : a.choices job events b)
    (grants : BranchGrants a.p.c e (a.join b) z rs)
    (action : Finalize a.p.c (final e rs) (a.p.rebuilt z) u ts) :
    a.call job events b z u.arg ∧
      Changed a.p.c e db (completed a.p rs ts) (replaced a.p) u := by
  have built := pack.1 _ _ _ _ _ _ cur.inputs ready.2.2.1 ready.2.2.2 grants
  obtain ⟨call, changed⟩ := choices z built.2.1
  have done := finish a.p _ _ _ _ _ _ _ cur.inputs cur.live cur.distinct built
    (changed built.2.2.1) action
  exact ⟨call u.arg, done.2⟩

theorem innerLaw (law : Repair.InnerLaw) (pack : PackLaw) (finish : JoinLaw) :
    InnerLaw := by
  intro a d s e db m p r u ts cur found saved keys sound action
  have access : a.Access e db := ⟨cur.parent, cur.peerSaved.1.trans found,
    cur.peerSaved.2.trans saved, keys⟩
  obtain ⟨_, _, single, multiple⟩ := law a e db access
  cases action with
  | child x grants endCall =>
    obtain ⟨ready, choices⟩ := single x (Cascade.valid cur.inputs.2.2 sound)
    obtain ⟨call, changed⟩ := nested pack finish cur ready choices grants endCall
    exact ⟨⟨_, call⟩, changed⟩
  | branch b grants endCall =>
    obtain ⟨ready, choices⟩ := multiple b sound.1
    obtain ⟨call, changed⟩ := nested pack finish cur ready choices grants endCall
    exact ⟨⟨_, call⟩, changed⟩

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

variable {c : Config} {d e : Directory} {s db : Store} {p q : Page} {nd : Node}
  {m : Nat} {rs ts : List Request} {ids zs : List Page} {j : Job} {r u : Reply}
  {h : Grant} {ys : List Entry} {w : Parent} {hs : List Driver.Hop}

theorem actionLaw (pages : PageLog.Law) (repair : Repair.Law) : ActionLaw := by
  have single := finalLaw pages
  have pair := joinLaw pages single
  intro w p d s e db m r u ts ps base cur sound action
  cases action with
  | simple act => exact localLaw repair single w d s e db m p r u ts cur sound act
  | inner page ps ks found saved keys act =>
    exact innerLaw repair.2.2.2.1 packLaw pair ⟨w, page, ps, ks⟩ d s e db m p r u ts
      cur found saved keys (sound (by cases act <;> intro eq <;> cases eq)) act
  | near j page ys found saved act =>
    exact nearLaw pages repair.2.2.2.2 packLaw single pair w j page ys d s e db
      m p u ts _ base cur found saved (sound (fun eq => nomatch eq)) act

theorem append (pages : PageLog.Law) (base : Inputs c d s) (config : w.c = c)
    (lower : ResultAt c d s m p rs ids r)
    (upper : Repaired w (final d rs) db r u ts zs) :
    ResultAt c d s m w.parent (rs ++ ts) (ids ++ zs) u := by
  subst c
  obtain ⟨_, run, keep, sound⟩ := upper
  refine ⟨verified pages base.1 base.2.1 base.2.2
    (SpliceRun.combine lower.1.1 run.1), ?_, ?_⟩
  · intro q nd found off
    have same := lower.2.1 q nd found (fun m => off (List.mem_append.mpr (.inl m)))
    have live := (SpliceRun.preserved same).trans found
    exact SpliceRun.untouched same
      (keep q nd live (fun m => off (List.mem_append.mpr (.inr m))))
  · rw [SpliceRun.finalApp]
    exact sound d s m w.parent

theorem last {v : Data} (w : Parent) (u : Reply) :
    Driver.top (hs ++ [save w u]) v = u.arg := by
  induction hs generalizing v with
  | nil => rfl
  | cons h hs ih => exact ih

end TreeFlow.RemovePath
