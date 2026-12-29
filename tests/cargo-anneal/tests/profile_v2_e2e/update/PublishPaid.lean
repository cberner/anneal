-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishCharge

namespace Update.Publish.Trail
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath PageLog
open PlanDelete Direct.Repair

variable {b : Bool} {w : Parent} {u : Reply} {last : End} {ts : List Request}

theorem pruned (p : Page)
    (paid : final w.without last (ending b w.c w.without last).start.inputs =
      some ts) :
    writes w p (.empty last) gone (Returned (prune b w last) u.arg) =
      some (ts ++ releases [w.parent]) := by
  let t := (ending b w.c w.without last).start.inputs
  let es := count w.a :: (Direct.Repair.children w 0 w.a.ps ++
    count w.a :: count w.a :: Direct.Repair.keys w 0 w.kept)
  change (do
    let after ← final (assemble ⟨[], []⟩ es) last t
    some (after ++ releases [w.parent])) = _
  unfold es
  rw [without, paid]
  rfl

theorem spared (p : Page) (a : Leaves) (xs : List Entry) (buf : Bytes)
    (ok : positions a.sel = some a.ids)
    (paid : final a.exchanged last (ending b a.c a.exchanged last).start.inputs =
      some ts) :
    writes a.p p (.spare xs a.peer a.single ⟨a.q, buf⟩ last)
      (pendingLeaf a.page a.sel) (Returned (spare b a last) u.arg) =
      some (⟨a.q, .buildLeaf buf (a.cut.survivorsOf xs)⟩ ::
        (ts ++ releases [a.p.parent])) := by
  let t := (ending b a.c a.exchanged last).start.inputs
  change (do
    let ids ← positions a.sel
    let data ← surviving a.page xs (Direct.Repair.rows a)
    let after ← final (Leaves.mk a.p a.page a.peer ids a.single a.q).exchanged last t
    some (Request.mk a.q (.buildLeaf buf data) :: (after ++ releases [a.p.parent]))) = _
  rw [ok, kept a xs ok]
  dsimp only [bind, Option.bind]
  rw [paid]

theorem merged (p : Page) (a : Leaves) (xs ys : List Entry)
    (gs : Direct.Cuts.Buffers) (k : Bytes) {z rs}
    (granted : gs.leaf (together a xs ys) k = (z, rs))
    (ok : positions a.sel = some a.ids)
    (paid : final (a.p.rebuilt z) last
      (ending b a.c (a.p.rebuilt z) last).start.inputs = some ts) :
    writes a.p p (.merge xs ys a.peer a.single a.q gs k last)
      (pendingLeaf a.page a.sel) (Returned (merge b a xs ys gs k last) u.arg) =
      some (completed a.p rs ts) := by
  let actual := together a xs ys
  let t := (ending b a.c (a.p.rebuilt z) last).start.inputs
  dsimp only [merge]
  rw [granted]
  change (do
    let data ← rows a.page a.peer xs ys (mix b a)
    let dest ← (deliver b a.m (Rebuild.divide a.c actual) z)[1]?.bind destinations
    let (allocated, sep) ← buffers gs dest
    let after ← final (a.p.rebuilt dest) last t
    some ((allocated.leaf data sep).2 ++
      (after ++ (Direct.Repair.last b a.m u.arg).filterMap retired))) = _
  rw [togetherRows _ _ _ _ ok, given, lastFree]
  dsimp only [bind, Option.bind]
  rw [paid]
  have award := awardLeaf actual k gs
  unfold actual at award
  rw [granted] at award
  cases h : buffers gs z with
  | none =>
    change (do
      let (allocated, sep) ← buffers gs z
      some (allocated.leaf actual sep).2) = some rs at award
    rw [h] at award
    cases award
  | some pay =>
    obtain ⟨allocated, sep⟩ := pay
    change (do
      let (g, y) ← buffers gs z
      some (g.leaf actual y).2) = some rs at award
    rw [h] at award
    cases Option.some.inj award
    rfl

theorem inside (p : Page) (a : Pair) (g : Direct.Cuts.Group)
    (gs : Direct.Cuts.Buffers) {z rs}
    (granted : gs.branch (a.join g.nodes) = (z, rs))
    (paid : final (a.p.rebuilt z) last
      (ending b a.p.c (a.p.rebuilt z) last).start.inputs = some ts) :
    writes a.p p (.inner a.page a.ps a.ks gs last) g.reply.arg
        (Returned (inner b a gs last g) u.arg) =
      some (completed a.p rs ts) := by
  let actual := a.join g.nodes
  let m := match g with
    | .child x => a.start x
    | .branch v => a.partialGroup v
  let es := match g with
    | .child x => singleton b a x
    | .branch v => Direct.Repair.group b a v
  have sent : assemble a.data es = actual := by
    unfold es actual
    cases g with
    | child x => exact innerChild _ _ _
    | branch v => exact innerGroup _ _ _
  have peer : m.p = a.p := by unfold m; cases g <;> rfl
  unfold inner
  rw [granted]
  change (do
    let dest ← (deliver b m (a.need g.nodes) z)[1]?.bind destinations
    let (allocated, _) ← buffers gs dest
    let after ← final (a.p.rebuilt dest) last
      (ending b m.p.c (m.p.rebuilt z) last).start.inputs
    some ((allocated.branch (assemble a.data es)).2 ++
      (after ++ (Direct.Repair.last b m u.arg).filterMap retired))) = _
  rw [sent, given, lastFree, peer]
  dsimp only [bind, Option.bind]
  rw [paid]
  have award := awardBranch actual gs
  unfold actual at award
  rw [granted] at award
  change (do
    let (g, _) ← buffers gs z
    some (g.branch actual).2) = some rs at award
  cases h : buffers gs z with
  | none => rw [h] at award; cases award
  | some pay =>
    obtain ⟨allocated, sep⟩ := pay
    rw [h] at award
    cases Option.some.inj award
    rfl

end Update.Publish.Trail
