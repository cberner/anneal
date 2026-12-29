-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishPaid
import EntryAscend
import EntryCuts
import Init.Data.BitVec.Lemmas

namespace Update.Publish
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath PageLog
open Direct.Repair BuilderBudget

private theorem readBack {α : Type} (f : Data → Option α) (g : α → Data)
    (eq : ∀ x, f (g x) = some x) (xs : List α) :
    items f (xs.map g) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, items, eq]
    dsimp only [bind, Option.bind]
    rw [ih]

theorem selector (j : Job) : positions j.sel = some j.a.ids := by
  have all := readBack index Data.word (fun _ => rfl) j.a.ids
  unfold Job.sel Finish.selector
  cases j.single with
  | false => exact all
  | true =>
    cases h : j.a.ids with
    | nil => rfl
    | cons x xs =>
      rw [h] at all
      cases xs with
      | nil => rfl
      | cons => exact all

theorem parts (v : Parts) : group v.result = some v := by
  have one : ∀ x, node (entryChild x) = some x := by
    rintro ⟨q, n⟩
    exact congrArg (fun a => some (q, a))
      (show BitVec.ofNat 128 n.toNat = n by simp)
  change (do
    let ns ← items node (v.nodes.map entryChild)
    let ks ← items key (v.keys.map Data.bytes)
    some (Parts.mk ns ks)) = _
  rw [readBack node entryChild one, readBack key Data.bytes (fun _ => rfl)]
  rfl

private theorem promotion (x : Child) :
    group (collapse x.1 x.2.toNat) = some (Pair.root x) :=
  congrArg (fun a => some (Pair.root (x.1, a)))
    (show BitVec.ofNat 128 x.2.toNat = x.2 by simp)

private theorem result {w : Parent} {u ts z rs last}
    (eq : finish (w.rebuilt z) last = some (u, ts)) :
    joined w last (z, rs) = some (u, completed w rs ts) := by
  unfold joined rebuilt
  dsimp only
  rw [eq]
  rfl

private theorem unpack (g : Direct.Cuts.Group) :
    Trail.partialBranch g.reply.arg = some g := by
  cases g with
  | child x =>
    exact congrArg (fun k => some (Direct.Cuts.Group.child (x.1, k)))
      (show BitVec.ofNat 128 x.2.toNat = x.2 by simp)
  | branch v =>
    have one : ∀ x, node (entryChild x) = some x := by
      rintro ⟨q, n⟩
      exact congrArg (fun a => some (q, a))
        (show BitVec.ofNat 128 n.toNat = n by simp)
    change (do
      let ns ← items node (v.nodes.map entryChild)
      let ks ← items key (v.keys.map Data.bytes)
      some (Direct.Cuts.Group.branch ⟨ns, ks⟩)) = _
    rw [readBack node entryChild one, readBack key Data.bytes (fun _ => rfl)]
    rfl

variable {w : Parent} {e d : Directory} {s db : Store}
    {p : Page} {r : Reply} {m : Nat} {pick : Separator}

-- The buffer, sibling and end of this repair come from the actual
-- primitive call. Its input group must instead be decoded from the
-- returned child. Both the calculation and the controller run must
-- use this same call.
private def Answers (byte : Bool) (w : Parent) (p : Page) (g : Data)
    (r : Reply) (op : Direct.Cuts.Read) :=
  let step := op.apply w p
  let child := Guard.reply r.arg g
  apply w p (repairCall op) child = some (step.r.arg, step.rs) ∧
    Trail.Charged byte w p (repairCall op) child step.r.arg step.rs

private theorem limit {a : Pair} {v : Parts} (ready : a.Ready e db v) :
    a.count + v.nodes.length < 2 ^ 64 := by
  rw [← ready.1, ready.2.2.1.count]
  exact Nat.lt_of_le_of_lt (Nat.succ_le_succ ready.2.2.1.limit) (by decide)

private theorem innerRun (b : Bool) (law : TreeFlow.Repair.InnerLaw) (a : Pair) (g : Data)
    (cur : Current a.p d s e db p) (sound : Sound a.p.c d s m p e r)
    {z : Direct.Cuts.Group} {gs f}
    (op : Direct.Cuts.Read.Allowed pick a.p p d s e r (.inner a.page a.ps a.ks z gs f)) :
    Answers b a.p p g r (.inner a.page a.ps a.ks z gs f) := by
  obtain ⟨eq, found, saved, keys, space, room⟩ := op
  subst r
  have access : a.Access e db := ⟨cur.parent, cur.peerSaved.1.trans found,
    cur.peerSaved.2.trans saved, keys⟩
  obtain ⟨ok, _, one, branch⟩ := law a e db access
  have grants := Direct.Cuts.Buffers.checkedBranch space
  let pair := gs.branch (a.join z.nodes)
  let last := lastCall f
  let u := (f.finish (a.p.rebuilt pair.1)).1
  let plan := Trail.inner b a gs last z
  obtain ⟨sub, paid, out⟩ := Trail.closing room
    (finished b (Direct.Cuts.Size.checked room))
  refine ⟨?_, _, plan, Trail.Returned plan u.arg, rfl, ?_, ?_,
    Trail.inside (u := u) p a z gs (z := pair.1) (rs := pair.2) rfl paid⟩
  · change (do
      let v ← group z.reply.arg
      joined a.p last (gs.branch (a.join v))) = _
    have decoded : group z.reply.arg = some z.nodes := by
      cases z with
      | child x => exact promotion x
      | branch v => exact parts v
    rw [decoded]
    exact result out
  · change (do
      let v ← Trail.partialBranch z.reply.arg
      some (Trail.inner b a gs last v)) = _
    rw [unpack]
    rfl
  · dsimp only [plan, Trail.inner]
    cases z with
    | child x =>
      have ready := (one x (Cascade.valid cur.inputs.2.2 sound)).1
      have built := packLaw.1 _ _ _ _ _ _ cur.inputs ready.2.2.1 ready.2.2.2 grants
      exact Trail.sweepRun (u := u)
        (startOne ok (send ok (deliverOne b ok (limit ready)) _ _ built.2.1 u.arg)) sub
    | branch v =>
      have ready := (branch v sound.1).1
      have built := packLaw.1 _ _ _ _ _ _ cur.inputs ready.2.2.1 ready.2.2.2 grants
      exact Trail.sweepRun (u := u)
        (startGroup ok (send ok (deliverGroup b ok (limit ready)) _ _ built.2.1 u.arg)) sub

-- Start with the actual primitive read. Obtain the adjacent page
-- from the current store and the replies from this helper's execution.
theorem receipt (b : Bool) (pages : PageLog.Law) (law : TreeFlow.Repair.Law)
    (base : Inputs w.c d s) (cur : Current w d s e db p)
    (sound : Sound w.c d s m p e r) {op : Direct.Cuts.Read}
    (service : op.Allowed pick w p d s e r) (g : Data) :
    let step := op.apply w p
    let child := Guard.reply r.arg g
    apply w p (repairCall op) child = some (step.r.arg, step.rs) ∧
      Trail.Charged b w p (repairCall op) child step.r.arg step.rs := by
  cases op with
  | redirect q own dst =>
    obtain ⟨eq, _⟩ := service
    subst r
    let a := patch w p q dst
    let plan := Trail.replace b a own
    have run := updated b a own (Direct.Repair.replaced b a own)
    exact ⟨rfl, subtree q, plan, Trail.Returned plan (a.answer own),
      rfl, rfl, Trail.redirectRun run,
      Trail.redirectPaid (w := w) (p := p) (q := q) (own := own) dst b⟩
  | drop f =>
    obtain ⟨eq, room⟩ := service
    subst r
    let u := (f.finish w.without).1
    have run := dropped b w (TreeFlow.Repair.valid pages cur.parent)
      (Direct.Cuts.Size.checked room)
    obtain ⟨sub, paid, out⟩ := Trail.closing room run.1
    let plan := Trail.prune b w (lastCall f)
    refine ⟨?_, gone, plan, Trail.Returned plan u.arg,
      rfl, rfl, Trail.pruneRun run sub, Trail.pruned (w := w) (u := u) p paid⟩
    change rebuilt w w.without (lastCall f) [] false = _
    rw [rebuilt, out]
    rfl
  | inner page ps ks z gs f =>
    exact innerRun b law.2.2.2.1 ⟨w, page, ps, ks⟩ g cur sound
      (pick := pick) (z := z) (gs := gs) (f := f) service
  | spare j page ys buf f =>
    obtain ⟨eq, found, saved, big, _, room⟩ := service
    subst r
    let a := neighbors w j page
    have earlier := old (page := page) base cur sound
    have current : a.Available e db ys :=
      ⟨cur.parent, cur.peerSaved.1.trans found, cur.peerSaved.2.trans saved⟩
    obtain ⟨ok, _, _, sel, _, many, len, _, _⟩ :=
      law.2.2.2.2 a d s j.xs e db ys earlier current
    have run := Direct.Repair.spared b ok many len big (Direct.Cuts.Size.checked room)
    obtain ⟨sub, paid, out⟩ := Trail.closing room run.1
    let last := lastCall f
    let plan := Trail.spare b a last
    let u := (f.finish a.exchanged).1
    have input : a.m.job.input = (Reply.leaf j).arg := congrArg (pendingLeaf j.a.page) sel
    have pos : positions a.sel = some a.ids := (congrArg positions sel).trans (selector j)
    refine ⟨?_, (Reply.leaf j).arg, plan,
      Trail.Returned plan u.arg, rfl, ?_, ?_, ?_⟩
    · simp only [repairCall, apply, Guard.reply, success, removed, Reply.arg, pendingLeaf,
        selector, bind, Option.bind]
      unfold rebuilt
      unfold neighbors at out
      rw [out]
      rfl
    · simp only [repairCall, Trail.prepare, Reply.arg, pendingLeaf, selector, bind, Option.bind]
      rfl
    · rw [← input]
      exact Trail.spareRun run sub
    · rw [← input]
      exact Trail.spared (u := u) p a j.xs buf pos paid
  | merge j page ys gs sep f =>
    obtain ⟨eq, found, saved, small, first, second, order, space, room⟩ := service
    subst r
    let a := neighbors w j page
    have earlier := old (page := page) base cur sound
    have current : a.Available e db ys :=
      ⟨cur.parent, cur.peerSaved.1.trans found, cur.peerSaved.2.trans saved⟩
    obtain ⟨ok, _, _, sel, _, many, len, _, togetherOK⟩ :=
      law.2.2.2.2 a d s j.xs e db ys earlier current
    obtain ⟨size, fit, packed, _⟩ := togetherOK small first second order
    have safe : a.cut.kept + a.n < 2 ^ 64 := by
      rw [← size]
      exact Nat.lt_of_le_of_lt fit.count (by decide)
    have grants := (Direct.Cuts.Buffers.checkedLeaf space).1
    have built := packLaw.2 _ _ _ _ _ _ cur.inputs packed grants
    have run := combined b ok many len small safe j.xs ys _ built.2.1
      (Direct.Cuts.Size.checked room)
    obtain ⟨sub, paid, out⟩ := Trail.closing room run.1
    let last := lastCall f
    let pair := gs.leaf (together a j.xs ys) sep
    let plan := Trail.merge b a j.xs ys gs sep last
    let u := (f.finish (w.rebuilt pair.1)).1
    have input : a.m.job.input = (Reply.leaf j).arg := congrArg (pendingLeaf j.a.page) sel
    have pos : positions a.sel = some a.ids := (congrArg positions sel).trans (selector j)
    refine ⟨?_, (Reply.leaf j).arg, plan,
      Trail.Returned plan u.arg, rfl, ?_, ?_, ?_⟩
    · simp only [repairCall, apply, Guard.reply, success, removed, Reply.arg, pendingLeaf,
        selector, bind, Option.bind]
      exact result out
    · simp only [repairCall, Trail.prepare, Reply.arg, pendingLeaf, selector, bind, Option.bind]
      rfl
    · rw [← input]
      exact Trail.sweepRun run.2 sub
    · rw [← input]
      exact Trail.merged (u := u) p a j.xs ys gs sep (z := pair.1) (rs := pair.2)
        rfl pos paid

end Update.Publish
