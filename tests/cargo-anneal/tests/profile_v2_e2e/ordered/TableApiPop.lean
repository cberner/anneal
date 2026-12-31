-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopStored
import TableApiPopLocate
import TableApiPopSearch
import TableApiPopRelease
import TableApiPopKey
import TableApiPopLoop
import TableApiPopCursor

namespace TableApi.Pop
open Spec Dispatch Point

open TreeFlow.RemovePath

private theorem rootPage {d s a} (live : TreeFlow.Driver.Search.Open d s true a) :
    s a.p = some a.image := by
  cases a with
  | stop => exact live.2.1
  | frame => exact live.2.1

private theorem publicResult (c root last out) : Delivers c root last out :=
  fun name => (wrapper name c root last).1 out

-- Combine the actual two-stage seek, immediate removal, reverse parent
-- loop and release. Use the same page-plan execution that supplies the
-- old-value and cardinality result for point deletion.
private theorem mutation {f c cmp pick ins del}
    (types : Types f c) (order : KeyOrder c cmp) (keep : TreeCheck.Preserve c pick)
    (runs : Update.Executes f c cmp pick ins del) : Mutation f c cmp pick := by
  intro σ a z d contract tracked h t base last
  obtain ⟨x, e, kept, loc⟩ := side types order base last
  refine ⟨x, e, kept, loc, ?_⟩
  intro j w g sum grants
  let u := w.up j
  let root := Direct.Cuts.install g u.r
  let i := Index last x.tip.pos
  obtain ⟨opened, erase⟩ := Direct.Cuts.Path.checked grants.localReads
  have install := Direct.Cuts.installed grants.space
  obtain ⟨checked, calls, _⟩ := keep.2.2.2 j d (a.read z) h t u.t u.hs u.r u.rs u.ids
    sum.toNat root.1 root.2 base grants.cfg grants.top (Update.small base) erase install
  have seen := (checked.2.2.2.2.2.2.2.2 grants.single).1
  obtain ⟨fields, row⟩ := matchSlot base loc grants opened
  have atRoot := rootPage seen
  rw [grants.top] at atRoot
  have route := sampled order base grants.top seen grants.index row
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp row
  have key := (fields.entry bound).1
  rw [eq] at key
  have fits := Scan.Read.sized types.1 key
  have native := keyBuilt (f := f) (j := j) (grants.cfg.symm ▸ types)
    (grants.cfg.symm ▸ fields) row
  have published := (runs (Update.Output f c cmp) (fun _ _ _ _ _ _ _ _ _ out => out)).2.2
  have finish := (published.2 σ a z d contract tracked).2 h t j w g sum e.1 base fits
    grants.cfg grants.top grants.single grants.allow route grants.localReads grants.space
  have actual := (calls.2.2 grants.single).2.2 grants.allow i grants.index
  rw [grants.cfg, grants.top] at actual
  have nonempty := List.length_pos_iff.mpr (base.image.nonempty base.1.2.2)
  have done := released order base loc grants row finish
  obtain ⟨y, ran⟩ := done.1
  have drop := (done.2 y ran).2.2.1
  have link := slot grants.cfg grants.index grants.single grants.allow types fields row
    checked.2.2.2.2.1 native drop
  let k := keyGuard j i e.1
  let v := Update.Guard.payload c j.a.p j.a.page i e.2 (Update.Guard.source j)
  have loop := loopLaw c t.root sum.toNat t.rows.length nonempty j.a.old i u.hs j.reply.arg k v
  have returned := loop.2.1 (fun _ => none)
  dsimp only at returned
  rw [loop.2.2] at returned
  exact ⟨atRoot, row, native, ready _ _ _ _ _ _ _, taken _ _ _ _ _ _ _ loc.index,
    calls.1, checked.2.2.2.2.2.2.1, actual, loop,
    publicResult _ _ _ _, link, returned, done⟩

theorem law (update : Update.Production) (runs : Update.Native) : Law := by
  have code := update.1.2.2.2.2
  refine ⟨⟨cursorLaw, loopLaw⟩, fun c last => ⟨empty _ _, publicResult _ _ _ _⟩, ?_, ?_⟩
  · intro c
    exact mutation ⟨rfl, rfl⟩ (WordOrder.total { c with valueWidth := some 8 })
      (code c).1.2.2 (runs.1 c)
  · intro c
    exact mutation ⟨rfl, rfl⟩ (ByteKeys.total { c with keyWidth := none, valueWidth := none })
      (code c).2.2.2 (runs.2 c)

private theorem fromStore {f c cmp pick} (order : KeyOrder c cmp)
    (keep : TreeCheck.Preserve c pick) (popLaw : Mutation f c cmp pick) :
    FromStore f c cmp pick := by
  intro σ a start d contract tracked h t base limits last sum
  refine ⟨fun e => ⟨publicResult _ _ _ _, fun name => (wrapper name _ _ _).2 e⟩, ?_⟩
  obtain ⟨x, e, kept, loc, pop⟩ := popLaw σ a start d contract tracked h t base last
  refine ⟨x, e, kept, loc, ?_⟩
  intro supply reserve
  obtain ⟨j, w, g, grants, depth, returned, own, seek⟩ :=
    provision order keep base limits loc reserve
  exact ⟨j, w, g, grants, depth, returned, own, seek, pop j w g sum grants⟩

theorem progress (update : Update.Production) (pops : Law) : Progress := by
  have code := update.1.2.2.2.2
  refine ⟨pops.2.1, ?_, ?_⟩
  · intro c
    exact fromStore (WordOrder.total { c with valueWidth := some 8 })
      (code c).1.2.2 (pops.2.2.1 c)
  · intro c
    exact fromStore (ByteKeys.total { c with keyWidth := none, valueWidth := none })
      (code c).2.2.2 (pops.2.2.2 c)

end TableApi.Pop
