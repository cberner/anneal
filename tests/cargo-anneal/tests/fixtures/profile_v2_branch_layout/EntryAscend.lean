-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryAscendSpec
import EntryCombine
import EntrySpare
import EntryOpen
import EntryGroup
import EntrySingle
import EntryRedirect
import RemovePathAction

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

variable {b : Bool} {w : Parent} {e d : Directory} {s db : Store}
  {p : Page} {r u : Reply} {ts : List Request} {ps : List Page} {m : Nat}

-- A branch split can propagate two nodes even on deletion. The
-- capacity argument must fit before the builder sees either source.
private theorem limit {a : Pair} {v : Parts} (ready : a.Ready e db v) :
    a.count + v.nodes.length < 2 ^ 64 := by
  rw [← ready.1, ready.2.2.1.count]
  exact Nat.lt_of_le_of_lt (Nat.succ_le_succ ready.2.2.1.limit) (by decide)

private theorem inside (b : Bool) (law : TreeFlow.Repair.InnerLaw) (a : Pair)
    (cur : Current a.p d s e db p) (found : d (peer a.p) = some (.branch a.ps a.ks))
    (saved : s (peer a.p) = some a.page) (keys : Keys a.ks)
    (sound : Sound a.p.c d s m p e r) (act : Inner a e r u ts) :
    InsideRun b a e r u ts := by
  have access : a.Access e db := ⟨cur.parent, cur.peerSaved.1.trans found,
    cur.peerSaved.2.trans saved, keys⟩
  obtain ⟨ok, _, one, group⟩ := law a e db access
  cases act with
  | child x grants f =>
    have ready := (one x (Cascade.valid cur.inputs.2.2 sound)).1
    have built := packLaw.1 _ _ _ _ _ _ cur.inputs ready.2.2.1 ready.2.2.2 grants
    refine .child x grants f ⟨finished b f, ?_⟩
    exact startOne ok (send ok (deliverOne b ok (limit ready)) _ _ built.2.1 u.arg)
  | branch v grants f =>
    have ready := (group v sound.1).1
    have built := packLaw.1 _ _ _ _ _ _ cur.inputs ready.2.2.1 ready.2.2.2 grants
    refine .branch v grants f ⟨finished b f, ?_⟩
    exact startGroup ok (send ok (deliverGroup b ok (limit ready)) _ _ built.2.1 u.arg)

private theorem applyStep (b : Bool) (pages : PageLog.Law)
    (law : TreeFlow.Repair.Law) (base : Inputs w.c d s)
    (cur : Current w d s e db p) (sound : Sound w.c d s m p e r)
    (action : Action w p d s e r u ts ps) :
    Applied b w p d s e r u ts ps := by
  cases action with
  | simple act =>
    cases act with
    | redirect q g own _ =>
      exact .redirect q g own (updated b _ own (replaced b _ own))
    | drop f =>
      exact .drop f (dropped b w (TreeFlow.Repair.valid pages cur.parent) f)
  | inner page ps ks found saved keys act =>
    exact .inner page ps ks found saved
      (inside b law.2.2.2.1 ⟨w, page, ps, ks⟩ cur found saved keys sound act)
  | near j page ys found saved act =>
    let l := neighbors w j page
    have prior := old (page := page) base cur sound
    have current : l.Available e db ys :=
      ⟨cur.parent, cur.peerSaved.1.trans found, cur.peerSaved.2.trans saved⟩
    obtain ⟨ok, _, _, sel, _, many, len, _, general⟩ :=
      law.2.2.2.2 l d s j.xs e db ys prior current
    refine .near j page ys found saved sel ?_
    cases act with
    | spare large buf _ f =>
      exact .spare large buf f (spared b ok many len large f)
    | merge small first second order grants f =>
      let ⟨size, fit, packed, _⟩ := general small first second order
      have safe : l.cut.kept + l.n < 2 ^ 64 := by
        rw [← size]
        exact Nat.lt_of_le_of_lt fit.count (by decide)
      have built := packLaw.2 _ _ _ _ _ _ cur.inputs packed grants
      exact .merge small grants f
        (combined b ok many len small safe j.xs ys _ built.2.1 f)

theorem ascend (b : Bool) (pages : PageLog.Law) (law : TreeFlow.Repair.Law)
    {j : Job} {t hs rs ids} (base : Inputs j.a.c d s)
    (walk : Walk j d s t hs r rs ids) :
    ResultAt j.a.c d s j.n t.p rs ids r ∧ Ascend b j d s t hs r rs ids := by
  induction walk with
  | start result => exact ⟨result, .start⟩
  | step w config frame _ act _ cur upper ih =>
    refine ⟨RemovePath.append pages base config ih.1 upper,
      .step w config frame ih.2 (applyStep b pages law (config.symm ▸ base)
        cur (m := j.n) ?_ act)⟩
    rw [config]
    exact ih.1.2.2

end Direct.Repair
