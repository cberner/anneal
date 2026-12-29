-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryRelease
import UpdateReplace

namespace Direct.Example
open Spec TreeFlow TreeFlow.Cascade TreeEdit PageLog Dispatch

-- An observed child reply replaces the recorded value even if the
-- latter differs. An unrelated service with the same arguments cannot
-- accept that reply in place of the recursive call.
theorem delivered (args : List Data) (v : Data) :
    Update.Frame.send v [.event (.call 29 args unit), .event (.call 183 args absent)] =
      some [.event (.call 29 args unit), .event (.call 183 args v)] ∧
    Update.Frame.send v [.event (.call 29 args absent)] = none :=
  ⟨rfl, rfl⟩

-- A one-row leaf larger than a base page cannot take another key.
-- Keep the existing leaf, allocate a sibling, then install a new root.
noncomputable def edge : Tip :=
  ⟨⟨bc, far, image, 999, 1, [1], [2]⟩, true, false, false,
    LeafCall.miss, rows, []⟩

def top : Rebuild.Grant := ⟨⟨3, 0, 0⟩, List.replicate 64 0⟩
noncomputable def growing := Reads.Path.leaf edge (.large fresh [])

private theorem edgeAllowed {s} (old : s far = some image) :
    growing.Allowed (byteSeparator none) current s := by
  have opened : edge.Open current s := by
    refine ⟨rfl, old, ⟨?_, ?_, by decide, by decide⟩, ?_, ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro _ h
      cases h
    · intro _ h
      cases h
    · intro x mem
      cases List.eq_of_mem_singleton mem
      decide
    · intro x mem
      cases List.eq_of_mem_singleton mem
      rfl
    · intro _ h
      cases h
  refine ⟨opened, ?_, rfl, ⟨by decide, by decide⟩,
    ⟨elsewhere (by decide), ⟨⟨by decide, by decide, by decide⟩,
      by decide, List.length_replicate, by decide, by decide⟩⟩,
    ⟨?_, by decide⟩, ?_⟩
  · intro bad
    cases bad
  · intro _ h
    cases h
  · intro x y last first
    cases last
    cases first
    rfl

private theorem edgeRoom : growing.up.Space bc top current := by
  intro k y h
  change some ([], fresh.p, stale) = some (k, y) at h
  cases h
  refine ⟨?_, ⟨⟨by decide, by decide, by decide⟩, by decide,
    List.length_replicate, by decide, by decide⟩⟩
  intro q node loc
  by_cases same : q.region = fresh.p.region
  · exact Or.inl (by rw [same]; decide)
  · change (if q.region = fresh.p.region ∧ q.index = fresh.p.index ∧
      q.order = fresh.p.order then some (.leaf [([1], [2])])
      else current q) = some node at loc
    rw [ite_eq_right (fun h => same h.1)] at loc
    exact elsewhere (by decide) _ _ loc

-- Drive the callbacks in the service contract, including a real
-- binary search of the original bytes and the root reservation.
private theorem edgeService {s} (old : s far = some image) :
    Update.Service.Insertion compareBytes (byteSeparator none) current s
      growing.up edge growing.base.2 := by
  obtain ⟨op, _, miss, big, room, key, sep⟩ := edgeAllowed old
  refine .leaf edge ⟨op.whereAt, op.saved, op.input, op.pairs, ?_, op.miss⟩
    (.inl ⟨⟨miss, big⟩, fresh, room, ?_⟩)
  · rfl
  · exact ⟨[], key, sep, rfl⟩

noncomputable def splitWrites :=
  growing.up.rs ++ (growing.up.install top).2

def Split (s : Store) :=
  Update.Public.Insert false bc Calls.insertBytes (present (header far 999 1))
    (present (header top.p 999 2)) [1] [2] absent ∧
  ∃ t : View, t.rows = rows ∧
    ∃ y, Run backend bc (cache s) splitWrites y ∧
      Update.Output false bc compareBytes s 0 (some t) [1] (some [2]) none
        y.read (some (top.p, stale)) 2 ∧
      ∃ ps ctx, (∃ obs, Update.Call.inserting false Calls.insertBytes 1
        growing.up.a top.p ps obs) ∧
        ∀ obs, Update.Call.inserting false Calls.insertBytes 1
          growing.up.a top.p ps obs →
          Update.Call.rootWrites top.buf obs.controller.events =
            some (growing.up.install top).2 ∧
          Update.Call.publications ctx ps top.buf obs = some splitWrites ∧
          obs.outer.value = success absent ∧
          obs.outer.cell = some (present (header top.p 999 2))

theorem splitOne (proof : Update.Native) {s} (ok : Created s) : Split s := by
  obtain ⟨_, _, old, t, name, items, base⟩ := ok
  have live : backend.Tracks (cache s) current := fun _ => rfl
  have runs := proof.2 cfg (Update.Output false bc compareBytes)
    (fun _ _ _ _ _ _ _ _ _ out => out)
  have root : Update.Service.splitRoot bc current growing.up
      (fun q rs => q = (top.p, stale) ∧ rs = (growing.up.install top).2) :=
    ⟨top, edgeRoom [] _ rfl, rfl, rfl⟩
  obtain ⟨_, _, sent, _, _, result⟩ := runs.1.2.1.2.1 Cache backend (cache s)
    current lawful live 0 t _ _ _ _ _ base rfl name.symm rfl (edgeService old) root
  have ready := (runs.1.1.2.2 Cache backend (cache s) current lawful live).2.1
    0 t growing top base rfl name.symm rfl (edgeAllowed old) edgeRoom
  unfold Update.Call.Inserted at ready
  rw [items] at ready sent result
  obtain ⟨ps, _, _, _, built, ⟨⟨visit, rs, y⟩, seen, decoded, ran⟩, all⟩ := ready
  have matchWrites := Option.some.inj (decoded.symm.trans (built visit seen).2)
  change rs = _ at matchWrites
  subst rs
  refine ⟨sent.2.2.2, t, items, y, ran, (result y ran).2,
    ps, Update.Publish.context growing, ⟨visit, seen⟩, ?_⟩
  intro obs observed
  have actual := (all ⟨obs, _, y⟩ ⟨observed, (built obs observed).2, ran⟩).2.1
  exact ⟨(built obs observed).1, (built obs observed).2,
    actual.2.2.2.2.2.2.2.2, actual.2.2.2.2.2.2.2.1⟩

-- Supply two reservations in actual call order. No path, edit, guard
-- or expected result enters the service test.
def grants : Update.Feed.Supply :=
  ⟨fun _ => false, fun i _ => if i = 0 then fresh else top⟩

noncomputable def add (s : Store) :=
  Primitive.insert (grants.input bc compareBytes) (byteSeparator none)
    current s bc 0 far 999 [1] [2]

private theorem adding {s} (old : s far = some image) :
    Primitive.Success (add s) := by
  obtain ⟨op, _, miss, big, room, key, _⟩ := edgeAllowed old
  unfold Primitive.Success add Primitive.insert
  rw [old]
  refine ⟨by decide, ⟨op.input, op.pairs, op.gap, ?_⟩, Or.inl
    ⟨⟨miss, big⟩, room, key, edgeRoom [] _ rfl, trivial⟩⟩
  intro h
  cases h

noncomputable def remove (s : Store) :=
  Primitive.delete (grants.input bc compareBytes) (byteSeparator none)
    current s bc 0 far [] true

private theorem deleting {s} (old : s far = some image) :
    Primitive.Success (remove s) := by
  unfold Primitive.Success remove Primitive.delete
  rw [Primitive.pull, old]
  refine ⟨⟨rfl, rfl⟩, ?_, trivial⟩
  intro h
  cases h

-- Read the new receiver through the outer invocation. The caller has
-- no path argument, chosen repair, expected reply or final state.
def PublicSplit (s : Store) :=
  Update.Call.Enabled (fun o => add s fun z =>
    Update.Feed.adding backend false Calls.insertBytes bc (cache s) 1 z o)
    (fun o => o.trace.outer.value = success absent ∧
      ∃ q, o.trace.outer.cell = some (Update.Call.headerOf q 2))

def PublicRemoval (s : Store) :=
  Update.Call.Enabled (fun o => remove s fun z =>
    Update.Feed.taking backend false Calls.deleteBytes bc (cache s) [] 999 1 z o)
    (fun o => Update.Call.Reads false o.held.read o.trace.outer.value (some content) ∧
      o.trace.outer.cell = some absent)

theorem viaFeed {p : Trusted.MirAst.Program} (receipt : Update.specs.property p) :
    ∃ s, Created s ∧ PublicSplit s ∧ PublicRemoval s := by
  obtain ⟨_, _, _, s, created, _⟩ :=
    createOne receipt.1.2.2.2.1 receipt.2.2.1
  refine ⟨s, created, ?_⟩
  obtain ⟨_, _, stored, t, root, items, base⟩ := created
  have live : backend.Tracks (cache s) current := fun _ => rfl
  have runs := receipt.2.2.2.1.2 cfg (Update.Output false bc compareBytes)
    (fun _ _ _ _ _ _ _ _ _ out => out)
  have feed := runs.1.2.2.1
  have original : Update.rows (some t) = rows :=
    (Update.singleton t).trans items
  constructor
  · have check := feed.1 Cache backend (cache s) current lawful live
      0 t grants 999 [1] [2] base
    unfold Update.Feed.Checked at check
    rw [root, items] at check
    obtain ⟨_, progress, all⟩ := check (adding stored)
    refine ⟨progress, ?_⟩
    intro o seen
    obtain ⟨read, q, n, cell, _, _, _, count, _, _, change⟩ := all o seen
    have size := change.length
    rw [original, count] at size
    have two : n = 2 := size
    exact ⟨read, q, two ▸ cell⟩
  · have check := feed.2.1 Cache backend (cache s) current lawful live
      0 t grants [] 999 base (fun h => by cases h)
    unfold Update.Feed.Checked at check
    rw [root, items] at check
    obtain ⟨_, progress, all⟩ := check (deleting stored)
    refine ⟨progress, ?_⟩
    intro o seen
    obtain ⟨read, q, cell, _, _, linked, _, _, _, change⟩ := all o seen
    obtain ⟨_, rfl⟩ := Update.last change original
    cases q with
    | none => exact ⟨read, cell⟩
    | some _ => cases linked


private theorem reserved {s} (old : s far = some image) :
    Update.Feed.reserveInsert grants (byteSeparator none) current s bc
      compareBytes 0 far 999 [1] [2] := by
  obtain ⟨_, _, miss, big, room, key, _⟩ := edgeAllowed old
  intro page same
  cases Option.some.inj (old.symm.trans same)
  rw [Update.Feed.growth]
  intro xs atFar
  have source : Primitive.leafAt current far = some rows := rfl
  cases Option.some.inj (source.symm.trans atFar)
  intro loc atSlot
  have seek : (grants.input bc compareBytes).seek far image [1] false =
      some (1, false) := rfl
  cases Option.some.inj (seek.symm.trans atSlot)
  exact Or.inl ⟨⟨miss, big⟩, room, key, edgeRoom [] _ rfl, trivial⟩

private theorem noRoomNeeded {s} (old : s far = some image) :
    Update.Feed.reserveDelete grants (byteSeparator none) current s bc
      compareBytes 0 far [] := by
  unfold Update.Feed.reserveDelete
  dsimp only
  rw [Update.Feed.shrink]
  intro page same
  cases Option.some.inj (old.symm.trans same)
  intro xs atFar
  have source : Primitive.leafAt current far = some rows := rfl
  cases Option.some.inj (source.symm.trans atFar)
  intro loc atSlot
  have seek : (grants.input bc compareBytes).seek far image [] false =
      some (0, true) := rfl
  cases Option.some.inj (seek.symm.trans atSlot)
  refine ⟨?_, trivial⟩
  intro h
  cases h

-- Consume all the child replies and writes from the observation. The
-- client knows the operation and the initial bytes, without predicting
-- the recursive answer, the writes or the contents of the final header.
def SplitAtRoot (s : Store) :=
  ∃ (a : Grow.Source) (g : Rebuild.Grant), ∃ ps ctx es tip,
    Update.Frame.Entered true tip a true ps es ∧
    a.p = far ∧ a.k = [1] ∧ a.v = [2] ∧
    Update.Call.Enabled (fun r : Update.Call.Insertion Cache =>
      Update.Call.fromChildren false Calls.insertBytes 1 a g.p es r.visit ∧
      Update.Call.publications ctx ps g.buf r.visit = some r.requests ∧
      Run backend bc (cache s) r.requests r.after)
    (fun r => r.visit.outer.value = success absent ∧
      ∃ q, r.visit.outer.cell = some (Update.Call.headerOf q 2) ∧
        ∃ h t, t.root = q.1 ∧
          let d := PageLog.final current r.requests
          backend.Tracks r.after d ∧ Starts bc d r.after.read h t ∧
          Update.Reach.Limits d t)

def RemoveAtRoot (s : Store) :=
  ∃ route guard j g start,
    Update.Call.Enabled (fun r : Update.Call.Deletion Cache =>
      Update.Call.deleting false Calls.deleteBytes bc route [] 999 1
        guard r.cell r.changes r.visit ∧
      Update.Publish.Closed true bc 0 j g start r.visit.reply
        r.events r.cell r.suffix ∧
      Run backend bc (cache s) (r.changes ++ r.suffix) r.held ∧
      Release backend bc r.held j r.after)
    (fun r =>
      Update.Call.Reads false r.held.read r.visit.outer.value (some content) ∧
      r.visit.outer.cell = some absent ∧
      let d := PageLog.final current ((r.changes ++ r.suffix) ++ j.pending)
      backend.Tracks r.after d ∧ RemovePath.Inputs bc d r.after.read)

theorem recorded {p : Trusted.MirAst.Program} (receipt : Update.specs.property p) :
    ∃ s, Created s ∧ SplitAtRoot s ∧ RemoveAtRoot s := by
  obtain ⟨_, _, _, s, created, _⟩ :=
    createOne receipt.1.2.2.2.1 receipt.2.2.1
  refine ⟨s, created, ?_⟩
  obtain ⟨_, _, stored, t, root, items, base⟩ := created
  have live : backend.Tracks (cache s) current := fun _ => rfl
  have runs := receipt.2.2.2.1.2 cfg (Update.Output false bc compareBytes)
    (fun _ _ _ _ _ _ _ _ _ out => out)
  have feed := runs.1.2.2.2
  have budget := atLimit receipt.2.2.1 root items base
  have original : Update.rows (some t) = rows :=
    (Update.singleton t).trans items
  constructor
  · have size : Grow.Input bc [1] [2] := (edgeAllowed stored).1.input
    have room := reserved stored
    rw [← root] at room
    obtain ⟨w, g, _, _, src, _, key, val, ready, ps, _, _, ⟨es, started, _, visits⟩,
      _, one, all⟩ :=
      feed.1 Cache backend (cache s) current lawful live 0 t grants 999 [1] [2]
        base budget size room
    rw [items] at one all visits
    obtain ⟨first, run, log⟩ := one
    refine ⟨w.up.a, g, ps, Update.Publish.context w, es, w.tip, started, src.trans root, key, val,
      ⟨first, (visits _).mpr run, log⟩, ?_⟩
    rintro r ⟨seen, writes⟩
    obtain ⟨requests, ret, _, read, _, _, _, count, _, _, change⟩ :=
      all r ⟨(visits _).mp seen, writes⟩
    have len := change.length
    rw [key, val, original, count] at len
    rw [key] at read
    have cell := ret.2.2.2.2.2.2.2.1
    have two : w.up.r.length rows.length = 2 := len
    rw [← requests] at ready
    obtain ⟨db, _, settles, _, next⟩ := ready
    obtain ⟨agree, tracked⟩ :=
      (settles Cache backend lawful (cache s) rfl live).2 r.after writes.2
    obtain ⟨h, v, atRoot, _, tree, limits⟩ := next _ rfl
    rw [← agree] at tree
    exact ⟨read, _, two ▸ cell, h, v, atRoot, tracked, tree, limits⟩
  · have room := noRoomNeeded stored
    rw [← root] at room
    have hit : lookup [] t.rows ≠ none := by
      rw [items]
      intro bad
      cases bad
    obtain ⟨j, w, g, _, _, ready, _, _, _, _, _, route, _, _, _, _, _, one, all⟩ :=
      feed.2.1 Cache backend (cache s) current lawful live 0 t grants [] 999
        base (fun h => by cases h) budget hit room
    rw [items] at one all
    refine ⟨route, _, j, g, _, one, ?_⟩
    intro r run
    obtain ⟨initial, _, tail, _, _, ret, read, _, pending, _, _, linked, _, _, _, change⟩ :=
      all r run
    rw [← initial, ← tail] at ready
    obtain ⟨db, _, settles, data, _⟩ := ready
    obtain ⟨agree, tracked⟩ :=
      (settles Cache backend lawful (cache s) rfl live).2 r.after
        (Run.append run.2.2.1 pending)
    rw [← agree] at data
    have cell := ret.2.2.2.2.2.2.2.1
    obtain ⟨_, rfl⟩ := Update.last change original
    cases eq : (Cuts.install g (w.up j).r).1 with
    | none => rw [eq] at cell; exact ⟨read, cell, tracked, data⟩
    | some _ => rw [eq] at linked; cases linked

-- A miss past the end of the leaf returns no guard.
-- No hypothesis on ownership or reservation replies is necessary.
theorem missRecorded {p : Trusted.MirAst.Program} (receipt : Update.specs.property p)
    {s} (ok : Created s) (f : Update.Feed.Supply) :
    ∃ (q : Driver.Search) (o : Update.Call.Visit) (y : Cache),
      Primitive.Returns (Primitive.miss (f.input bc compareBytes) current
        (backend.read (cache s)) bc 0 far [1]) q ∧ q.p = far ∧
      let m := Update.Call.deleteMethod false bc q [1] 999 1
      m.run Calls.deleteBytes (Driver.initial bc [1] true m.before)
        (some (Update.Frame.forwarded true false bc [1] absent q))
        (fun v => [Driver.loaded bc q.p q.image,
          Event.call Site.descendDelete (Driver.Args bc q.p q.image [1] true) v])
        none o ∧
      Run backend bc (cache s) [] y ∧ o.outer.value = success absent ∧
      o.outer.cell = some (present (header far 999 1)) := by
  obtain ⟨_, _, _, t, root, items, base⟩ := ok
  have live : backend.Tracks (cache s) current := fun _ => rfl
  have runs := receipt.2.2.2.1.2 cfg (Update.Output false bc compareBytes)
    (fun _ _ _ _ _ _ _ _ _ out => out)
  obtain ⟨q, search, atRoot, _, _, ⟨⟨o, y⟩, run⟩, all⟩ :=
    runs.1.2.2.2.2.2 Cache backend (cache s) current lawful live 0 t f [1] 999
      base (fun h => by cases h) (by rw [items]; rfl)
  have ret := (all (o, y) run).1
  have cell := ret.2.2.2.2.2.2.2.1
  change o.outer.cell = some (present (header q.p 999 t.rows.length)) at cell
  rw [atRoot, root, items] at cell
  rw [root] at search
  rw [items] at run
  exact ⟨q, o, y, search, atRoot.trans root, run.1, run.2,
    ret.2.2.2.2.2.2.2.2, cell⟩

end Direct.Example
