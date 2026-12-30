-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StagedEditsClient
import TableEventsProof
import ReaderEventsProof
import MoveTableProof

namespace MVCC.StagedEdits
open Reclaim Isolation PublicMap QueryCalls
open GuardOps (State)
open TreeStorage (children kept)

variable {f : File} {x : State} {w : Draft Rows} {s : ServiceOps.State}

theorem preserved (calls : QueryCalls.Law) {start finish : Store} {r : Root}
    (opened : Opened f start r)
    (frame : Frame (children f.format) (seed r) start finish) :
    (api f).present finish r := by
  have hit := ReaderEvents.resolved calls opened
  obtain ⟨_, n, v, _, _, before, _⟩ := opened
  have pair := (DirectoryMap.law f.format f.extra f.name start r).1 _ _ before
  have next := (DirectoryMap.law f.format f.extra f.name finish r).1 _ _ (kept before frame)
  have same : (api f).resolve finish r = (api f).resolve start r :=
    next.2.trans pair.2.symm
  rw [Api.present, same]
  exact hit

theorem initial {j : Work} {r : Root} (writer : Writing (api f) x w)
    (closed : w.pending = none) (absent : (api f).resolve x.store w.version.user.root = none)
    (created : (api f).resolve j.disk.arena.store r = some none) :
    PhysicalDriver.ChangeOf (api f) x w j (change (.bulk []) r [] w.version.system j none) := by
  have tree := writer.tree.2
  rw [Api.effective, closed, absent] at tree
  have same := PublicMap.unique tree (PublicMap.empty f x.store)
  refine .bulk [] r w.version.system none [] ?_ ⟨(fun h => by cases h), ?_⟩
  · rw [same]; exact .nil []
  · rw [Api.effective, created]
    exact PublicMap.empty f _

theorem oldRows {e : TableCaller.Edit} {result v j y}
    (writer : Writing (api f) x w)
    (step : TableEvents.Installed f x.work s.alloc (current f x w) e result v j y) :
    w.version.user.data = Update.rows e.before.tree := by
  obtain ⟨_, _, _, _, _, _, old, eq, _⟩ := step.edit
  exact (PublicMap.unique writer.tree.2 old.tree).trans eq

theorem law (tables : OrderedTrees.Law) (events : TableEvents.Law)
    (moves : MoveTable.Law) : Law := by
  intro f x s w ok usable live
  have calls := QueryCalls.law tables
  have writer := ok.writer w live
  have link := (usable writer.issued.2.2.2.2).aligned.memory
  constructor
  · intro q a seen
    have eq := (calls f x.store w.version.user.root).2.1 _ _ _ _ writer.tree.2 seen.2
    refine ⟨eq, ReaderEvents.resolved calls seen.1, ?_⟩
    rw [eq]
    exact (PublicMap.laws f).observe _ _ _ writer.tree.2 q
  intro c j y op
  cases op with
  | @edit e result v _ _ opened step apart =>
    have effect := events _ _ _ _ _ _ _ _ _ _ _ ok.sound link step
    have same := PageLineage.preserve step.memory _ _ apart
    refine ⟨effect.actions, .update _ _ _ _ _ _ _ (preserved calls opened same) ?_⟩
    rw [oldRows writer effect]
    exact effect.edit
  | create closed step named missing descriptor =>
    have effect := events _ _ _ _ _ _ _ _ _ _ _ ok.sound link step
    have pair := TableEvents.Client.create effect named missing TableBytes.law descriptor
    exact ⟨effect.actions, initial writer closed pair.1 pair.2⟩
  | @move a ret recv m _ _ opened same legal run service =>
    have moved := (moves _ _ _ _ _ _ ok.sound link legal).2 _ _ _ run
    have next := moved.2.2.2 _ _ _ service
    have present := preserved calls opened (MoveStore.separate service)
    refine ⟨next.1, .move _ _ _ (fun _ => present) ?_⟩
    change Moved f x.store (current f x w) j.disk.arena.store (MoveTable.after a)
    rw [same]
    exact next.2

end MVCC.StagedEdits
