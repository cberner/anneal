-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ObservedEditSpec
import ObservedCall
import EntryDriven
import EntryReads
import UpdateTip
import PublishInsert

namespace Update.Call
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open TreeFlow.Rebuild (Grant)

variable {d : Directory} {s : Store} {fixed : Bool} {b : Direct.Instance}
  {n : Nat} {q : Child} {w : Direct.Reads.Path}

private theorem source (path : Direct.Reads.Path) :
    origin path = Guard.which path.tip.own path.base.2 := by
  induction path with
  | leaf t e => cases e <;> rfl
  | branch _ _ _ ih => exact ih

private theorem constructorArg (path : Direct.Reads.Path) :
    fromPage path = prior path (slotValue path) := by
  unfold fromPage
  rw [source]
  cases slotValue path <;> rfl

private theorem marker {v g a right r rs ids}
    (hit : Guard.Carries fixed d s v g a right r rs ids) :
    r.old = some (guard 11) := by
  induction hit with
  | tip _ _ _ _ _ _ saved _ _ => exact saved
  | step _ _ _ _ _ same _ _ lower => exact same.trans lower

-- The local contact table for a decoded recursive answer is the
-- controller's exact list of calls. Both the wrapper proof and the
-- machine scheduler use this identity.
theorem contactsOf {g : Grant} {u : Direct.Reads.Up} {r : Result}
    (a : Source) (installed : q = (u.install g).1)
    (sibling : r.sibling = u.r.sibling) (left : r.left = u.r.left) :
    contacts a g.p (success r.arg) = (Direct.topCalls a r q).1 := by
  unfold contacts
  rw [Publish.decoded]
  let root := if r.sibling.isSome then (g.p, stale) else r.left
  have target : root = q := by
    unfold root
    rw [sibling, left, installed, Direct.Reads.Up.install]
    cases u.r.sibling <;> rfl
  change canonical a r root (success r.arg) = _
  rw [target]
  unfold canonical Direct.topCalls
  cases r.sibling <;> rfl

-- Recover the physical answer from the guard-bearing continuations.
-- Inserting the payload in the marker's place does not change the
-- subsequent builder calls or the length seen by the root setter.
private theorem supplied {g : Grant} {u : Direct.Reads.Up} {r : Result}
    {ps byte d db tip base a right ids rs prior}
    (typed : Point.typed fixed u.a.k) (value : Point.typed fixed u.a.v)
    (issued : Frame.Issued byte prior d db tip base a right ids rs ps)
    (stack : Frame.Answers ps (success r.arg))
    (raised : Direct.Raised (!fixed) b { u.a with n := n } r q)
    (installed : q = (u.install g).1)
    (sibling : r.sibling = u.r.sibling) (left : r.left = u.r.left)
    (count : r.length n = u.r.length n) (inserted : r.inserted = guard 0) :
    Enabled (inserting fixed b n u.a g.p ps)
      (fun x => (insertMethod fixed u.a n).returns x (success r.arg)
        (success (.fields [r.saved, guard 0])) r.saved (headerOf q (u.r.length n)) ∧
        x.controller.events = canonical { u.a with n := n } u.r q x.reply) := by
  let m := insertMethod fixed u.a n
  let a := { u.a with n := n }
  let init := initial u.a.c (.bytes u.a.k) (.bytes u.a.v) m.before
  let cell := headerOf q (u.r.length n)
  have same : canonical a u.r q (success r.arg) = (Direct.topCalls a r q).1 := by
    have len : r.length a.n = u.r.length a.n := count
    unfold canonical Direct.topCalls
    rw [sibling, left, len]
    cases u.r.sibling <;> rfl
  have routed : contacts a g.p (success r.arg) = canonical a u.r q (success r.arg) := by
    exact (contactsOf a installed sibling left).trans same.symm
  have seen : Direct.Observed (!fixed) u.a.c b init none
      (contacts a g.p (success r.arg)) (Direct.topCalls a r q).2
      (success (.fields [r.saved, guard 0])) (headerOf q (u.r.length n)) := by
    rw [routed, same, ← count, ← inserted]
    exact raised
  obtain ⟨inner, outer⟩ := (Public.controllers fixed u.a.c).1 m.before cell _ _ r.saved typed value
  obtain ⟨progress, all⟩ := through (m := m) (stack := some (Frame.pushed ps))
    (calls := contacts a g.p)
    (by
      obtain ⟨⟨p, ran⟩, unique⟩ := answer stack
      exact ⟨⟨p, (Frame.pushing issued _).mp ran⟩,
        fun q feed => unique q ((Frame.pushing issued _).mpr feed)⟩) seen inner outer
  refine ⟨progress, ?_⟩
  intro x runs
  have returns := all x runs
  have ok := runs.2.2.1
  rw [returns.1] at ok
  refine ⟨returns, ?_⟩
  rw [returns.1]
  exact (seen.2 _ runs.2.1 ok).1.trans routed

private theorem stack {g : Grant} (installed : q = (w.up.install g).1) {old : Option Bytes}
    (key : Point.typed fixed w.up.a.k) (value : Point.typed fixed w.up.a.v)
    (inserted : w.up.r.inserted = guard 0)
    (pages : PageLog.Law) (input : RemovePath.Inputs w.up.a.c d s)
    (right : w.up.right = true) {pick} (allowed : w.Allowed pick d s)
    (got : Guard.Received fixed b d s w q n old) :
    let u := w.up
    let r := response w old
    ∃ ps, Frame.Issued (!fixed) (prior w old) d s w.tip w.base.2
        u.a true u.ids u.rs ps ∧
      Frame.Layers (!fixed) (prior w old) s w ps ∧
      Enabled (inserting fixed b n u.a g.p ps)
        (fun x => (insertMethod fixed u.a n).returns x (success r.arg)
          (success (.fields [r.saved, guard 0])) r.saved (headerOf q (u.r.length n)) ∧
        x.controller.events = canonical { u.a with n := n } u.r q x.reply) ∧
      ∀ db, Reads fixed db (success r.saved) old := by
  cases old with
  | none =>
    obtain ⟨gone, _, raised, _⟩ := got
    have frames := Frame.rooted (fixed := fixed) (guard 11) pages input allowed
    have same : Frame.received (guard 11) w.up.r = w.up.r := by
      unfold Frame.received
      rw [gone]
      change { w.up.r with old := none } = _
      rw [← gone]
    rw [right, same] at frames
    obtain ⟨ps, sent, layers, ran⟩ := frames
    refine ⟨ps, sent, layers, supplied (u := w.up) key value sent ran raised installed rfl rfl rfl inserted, ?_⟩
    intro db
    change success w.up.r.saved = success absent
    rw [Result.saved, gone]
  | some v =>
    obtain ⟨carries, _, raised, _, read, _, saved⟩ := got
    let g := Guard.returned w v
    have frames := Frame.rooted (fixed := fixed) g pages input allowed
    have same : Frame.received g w.up.r = Guard.fill w.up.r g := by
      unfold Frame.received Guard.fill
      rw [marker carries]
      rfl
    rw [right, same] at frames
    obtain ⟨ps, sent, layers, ran⟩ := frames
    have count : (Guard.fill w.up.r g).length n = w.up.r.length n := by
      unfold Result.length
      rw [marker carries]
      rfl
    exact ⟨ps, sent, layers, supplied (u := w.up) key value sent ran raised installed rfl rfl count inserted,
      fun db => ⟨g, rfl, read, saved db⟩⟩

-- Read the original slot, before selecting a guard or replaying
-- any controller. The parent proof transports the lookup through
-- the separator slot obtained from that same branch.
private theorem fromSlot {pick c cmp h t}
    (order : KeyOrder c cmp) (present : Present c s d) (image : Image c d h t)
    (cfg : w.up.a.c = c) (root : w.up.a.p = t.root)
    (legal : w.Allowed pick d s) (past : w.up.r.old =
      (lookup w.up.a.k t.rows).map (fun _ => guard 11)) :
    slotValue w = lookup w.up.a.k t.rows := by
  induction w generalizing h t with
  | leaf tip e =>
    obtain ⟨opened, hit, grant⟩ := legal
    obtain ⟨choice, _⟩ := Direct.Reads.Leaf.checked hit grant
    change tip.a.c = c at cfg
    change tip.a.p = t.root at root
    subst c
    change (if tip.found then some tip.kv.2 else none) = lookup tip.a.k t.rows
    cases found : tip.found with
    | false =>
      have marker : tip.x.prev = (lookup tip.a.k t.rows).map (fun _ => guard 11) :=
        (tipReturns choice).2.symm.trans past
      unfold LeafCall.Slot.prev TreeFlow.Cascade.Tip.x at marker
      rw [found] at marker
      cases prev : lookup tip.a.k t.rows <;> rw [prev] at marker
      · rfl
      · cases marker
    | true =>
      have loc := (congrArg d root.symm).trans opened.whereAt
      have rows := (image.ofLeaf loc).2
      have actual : tip.old[tip.l.length]? = some (tip.a.k, tip.kv.2) := by
        rw [TreeFlow.Cascade.Tip.hit found, ← hit found]
        exact TreeFlow.atIndex
      have sorted := (fields present opened.whereAt opened.saved).2
      exact (((MapProof.find order (t := t) (rows.symm ▸ sorted) tip.a.k).1
        tip.kv.2).mpr (by rw [rows]; exact List.mem_of_getElem? actual)).symm
  | branch l e lower ih =>
    obtain ⟨op, ⟨_, loc⟩, path, args, _, _, reply⟩ := legal
    have sameOld := (Direct.Reads.BranchRead.checked reply).2.1
    change l.c = c at cfg
    rw [cfg] at loc
    obtain ⟨_, child, _, _, inside, atRoot, _, _, same⟩ :=
      descend false order present image (k := l.key) root op.whereAt
        op.saved op.child (fun _ _ h _ => unique order loc h)
    have source : lower.up.a.c = c := by rw [args]; exact cfg
    have page : lower.up.a.p = child.root := by rw [args]; exact atRoot
    have eq : lookup lower.up.a.k child.rows = lookup l.key t.rows := by
      rw [args]
      exact same.symm
    refine (ih inside source page path ?_).trans eq
    rw [eq]
    exact sameOld.symm.trans past

private theorem writes (n : Nat) (u : Direct.Reads.Up) (g : Grant) (reply : Data) :
    rootWrites g.buf (canonical { u.a with n := n } u.r (u.install g).1 reply) =
      some (u.install g).2 := by
  unfold canonical Direct.topCalls Direct.Reads.Up.install
  cases eq : u.r.sibling with
  | none => rfl
  | some item =>
    obtain ⟨k, page, sum⟩ := item
    have left : BitVec.ofNat 128 u.r.left.2.toNat = u.r.left.2 := by simp
    have right : BitVec.ofNat 128 sum.toNat = sum := by simp
    exact congrArg (fun f => some [Request.mk g.p ((f : Parts).build g.buf)])
      (show fork (u.r.left.1, BitVec.ofNat 128 u.r.left.2.toNat) k
          (page, BitVec.ofNat 128 sum.toNat) = fork u.r.left k (page, sum) by
        rw [left, right])

theorem inserted {σ : Type} {a : Direct.Backend σ} {c pick cmp} {post : Post}
    {x : σ} {h : Nat} {t : View} {g : Grant}
    (key : Point.typed fixed w.up.a.k) (value : Point.typed fixed w.up.a.v)
    (order : KeyOrder c cmp) (start : Starts c d (a.read x) h t)
    (cfg : w.up.a.c = c) (top : w.up.a.p = t.root)
    (right : w.up.right = true) (pages : PageLog.Law)
    (allowed : w.Allowed pick d (a.read x))
    (got : Guard.Received fixed b d (a.read x) w (w.up.install g).1
      t.rows.length (lookup w.up.a.k t.rows))
    (write : Direct.Written a c x d (w.up.rs ++ (w.up.install g).2) fun db =>
      post (a.read x) h (some t) w.up.a.k (some w.up.a.v) (lookup w.up.a.k t.rows)
        db (some (w.up.install g).1) (w.up.r.length t.rows.length)) :
    Inserted a fixed b c post x d h t w g := by
  have mark : w.up.r.inserted = guard 0 := by
    clear got write key value cfg top right
    induction w with
    | leaf t e => exact (tipReturns (Direct.Reads.Leaf.checked allowed.2.1 allowed.2.2).1).1
    | branch l e down ih =>
      obtain ⟨_, _, lower, _, _, _, branch⟩ := allowed
      exact (Direct.Reads.BranchRead.checked branch).2.2.trans (ih lower)
  have slot := fromSlot order start.1.2.2 start.image cfg top allowed (by
    cases old : lookup w.up.a.k t.rows <;> rw [old] at got
    · exact got.1
    · exact marker got.1)
  obtain ⟨ps, sent, layers, ⟨⟨visit, ran⟩, all⟩, old⟩ :=
    stack rfl key value mark pages (cfg.symm ▸ start.1) right allowed got
  rw [← slot, ← constructorArg] at sent layers
  obtain ⟨⟨y, published⟩, updated⟩ := write
  have decode := Publish.issued sent layers
  let ctx := Publish.context w
  have built : ∀ obs, inserting fixed b t.rows.length w.up.a g.p ps obs →
      rootWrites g.buf obs.controller.events = some (w.up.install g).2 ∧
      publications ctx ps g.buf obs = some (w.up.rs ++ (w.up.install g).2) := by
    intro obs observed
    have endRoot : rootWrites g.buf obs.controller.events = some (w.up.install g).2 := by
      rw [(all obs observed).2]
      exact writes _ _ _ _
    refine ⟨endRoot, ?_⟩
    rw [publications, decode _ observed.1]
    dsimp only [bind, Option.bind]
    rw [endRoot]
  obtain ⟨es, entered, agrees⟩ := Frame.fromRoot sent
  have entry : ∀ obs, fromEntry fixed b t.rows.length w.up.a g.p es obs ↔
      inserting fixed b t.rows.length w.up.a g.p ps obs := by
    intro obs
    exact and_congr (agrees (obs.reply :: obs.children)) Iff.rfl
  have live : ∀ obs, fromChildren fixed b t.rows.length w.up.a g.p es obs ↔
      inserting fixed b t.rows.length w.up.a g.p ps obs := by
    intro obs
    exact (and_congr (entered.nested (obs.reply :: obs.children)) Iff.rfl).trans (entry obs)
  refine ⟨ps, sent, layers, ⟨es, entered, entry, live⟩, built,
    ⟨⟨visit, _, y⟩, ran, (built visit ran).2, published⟩, ?_⟩
  rintro ⟨obs, rs, after⟩ ⟨observed, decoded, effect⟩
  have same := Option.some.inj (decoded.symm.trans (built obs observed).2)
  change rs = _ at same
  subst rs
  have returns := (all obs observed).1
  refine ⟨rfl, returns, slot, ?_, (updated after effect).2⟩
  have result := returns.2.2.2.2.2.2.2.2
  change Reads _ _ obs.outer.value _
  rw [result]
  exact old _

end Update.Call
