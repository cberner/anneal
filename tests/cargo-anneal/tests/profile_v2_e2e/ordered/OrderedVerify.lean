-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ModeClient
import MapEdits
import OrderedKeys
import TableReadLaws
import EndpointRows
import EndpointClient
import OwnedRead
import TableApiLaws
import TableApiPopClient
import TableApiExamples
import TableProgressLaws
import ProgressExamples
import MemberExamples
import MultiSet
import PredicateMap
import Entry
import LoanExamples
import GapOrder
import GapClient
import GapHistory
import MutEager
import MutGrowth
import MutSingleton
import MutVerify
import ResumeProof
import ResumeClient

namespace Ordered
open Trusted.MirSemantics

-- Use the same controller proof, selected root and service inputs for
-- each operation. The exported theorem includes the full composition.
theorem verify : UnitTheoremV2 ⟨Captured.program, specs⟩ := by
  let ⟨scope, width, profile, present, entry, unique, safe, result⟩ := Update.verify
  have observations := production result.2.2.1.2.1
  exact ⟨scope, width, profile, present, entry, unique, safe,
    result, observations, general result.1.2.2.2.1,
    native observations result.2.2.2.1,
    ⟨TableRead.law, TableRead.Edge.law, TableRead.Owned.law,
      TableApi.law result.2.2.1 result.2.2.2.1, TableProgress.law result.2.2.2.1,
      InsertRun.law, InsertRun.Resume.law, MutCursor.law,
      Edit.law (Update.issued result.2.2.1 result.2.2.2.1 result.2.2.2.2.2)
        observations,
      TableProgress.Multi.Map.law,
      TableProgress.Predicates.law MutCursor.law.exactlyOnce,
      TableProgress.Predicates.examples, histories observations, TableApi.Entry.law⟩,
    CheckModes.checked⟩

theorem selectedModes {p : Trusted.MirAst.Program} (ok : specs.property p) :
    CheckModes.Selection :=
  CheckModes.selected ok.2.2.2.2.2

open Spec Direct.Example

-- Start both operations on the same populated store. The old guard
-- and the new reader must disagree after replacement, even when the
-- new value is empty. Deletion leaves no row in either direction.
theorem observeEdits {p : Trusted.MirAst.Program} (checked : specs.property p) :
    ∃ s, Created s ∧
      (∃ y root, Direct.Run backend bc (cache s) [⟨far, tip.edit⟩] y ∧
        Update.Guard.value y.read (Update.Guard.returned editCall content) =
          some content ∧
        Count false 1 root ∧
        Get false bc compareBytes y.read [] (some []) root ∧
        Range (reader false bc compareBytes y.read) root
          .unbounded .unbounded [([], [])]) ∧
      (∃ z y, Direct.Run backend bc (cache s) job.immediate z ∧
        Direct.Release backend bc z job y ∧
        Count false 0 none ∧
        Get false bc compareBytes y.read [] none none ∧
        Range (reader false bc compareBytes y.read) none
          .unbounded .unbounded []) := by
  obtain ⟨changes, observations, _, _⟩ := checked
  obtain ⟨_, _, _, s, created, _⟩ :=
    createOne changes.1.2.2.2.1 changes.2.2.1
  obtain ⟨t, items, ⟨y, replaced, _, saved, hit⟩, z, db, removed, dropped, _, gone⟩ :=
    publicRun changes.2.2.2.1 created
  have reads := observations.2.2.2.2.2.2.2 cfg
  obtain ⟨_, _, root, _, after⟩ := reads.edited _ _ _ _ _ _ _ _ _ hit
  obtain ⟨_, _, last, empty, missing⟩ := reads.edited _ _ _ _ _ _ _ _ _ gone
  rw [Update.singleton, items] at after missing
  have key : Point.typed false [] := fun h => nomatch h
  refine ⟨s, created, ⟨y, root, replaced, saved, after.len, after.get [] key,
    (after.range .unbounded .unbounded trivial trivial).2.2.2⟩,
    z, db, removed, dropped, ?_⟩
  cases last with
  | none => exact ⟨missing.len, missing.get [] key,
      (missing.range .unbounded .unbounded trivial trivial).2.2.2⟩
  | some _ => cases empty

-- Exercise both layouts through the receipt. A missing root returns a
-- miss even if the resolver would fail on every page.
open TableRead in
theorem emptyTable {p} (checked : specs.property p) (tb : Bool) (name : Dispatch.Data) :
    let tree := Point.receiver (Point.ReadArgs.hint ⟨0, 0⟩) Point.absent Point.absent
    let t := table name tree
    Length (program tb) true t (Point.ok (.word 0)) ∧
    IsEmpty (program tb) true t (Point.ok (.test True)) ∧
    ∀ fault out, TableRead.Get (program tb) true (Direct.words cfg) compareWords
      store name tree (little 8 0) fault out ↔ out = Point.ok Point.absent := by
  have reads := checked.2.2.2.2.1.reads.2.2 tb true (Direct.words cfg)
    compareWords ⟨rfl, rfl⟩ (WordOrder.total { cfg with valueWidth := some 8 })
    store 0 none rfl (by decide) name ⟨0, 0⟩
  obtain ⟨_, ⟨len, empty⟩, get⟩ := reads
  refine ⟨(len _).mpr rfl, (empty _).mpr ?_, (get _ (fun _ => rfl)).2⟩
  change _ = Point.ok (.test (([] : List Entry) = []))
  simp

-- Reopen the singleton produced by the controller. Read back the value
-- of its empty key with both the cached root and the guard holding a page
-- reference in the model. Wrap that guard and read it again after the
-- cached page is released.
open TableRead in
theorem singletonTable {p} (checked : specs.property p) (tb : Bool)
    (name : Dispatch.Data) :
    let tree := Point.cached ⟨0, 7⟩ ⟨far, image⟩ 1
    let t := table name tree
    ∃ s g, Created s ∧ Length (program tb) false t (Point.ok (.word 1)) ∧
      IsEmpty (program tb) false t (Point.ok (.test False)) ∧
      TableRead.Get (program tb) false bc compareBytes s name tree []
        (fun _ => none) (Point.Reply.hit g).result ∧
      Point.ValueRead false g content ⟨2, g.source.image⟩ ∧
      ∃ owner, Owned.Build (program tb) false g Point.transaction owner ∧
        Owned.Read (program tb) false g ⟨1, g.source.image⟩ owner
          (.bytes content) := by
  have changes := checked.1
  obtain ⟨_, _, _, s, created, _⟩ :=
    createOne changes.1.2.2.2.1 changes.2.2.1
  have saved := created.2.2.1
  obtain ⟨t, page, items, _, valid, _⟩ := created.2.2.2
  have small : (Update.rows (some t)).length < 2 ^ 64 := by
    rw [Update.singleton, items]
    decide
  have reads := checked.2.2.2.2.1.reads.2.2 tb false bc compareBytes
    ⟨rfl, rfl⟩ (ByteKeys.total cfg) s 0 (some t) valid small name ⟨0, 7⟩
  rw [Update.singleton, items] at reads
  obtain ⟨raw, load, _, ⟨len, empty⟩, get⟩ := reads
  rw [page, saved] at load
  cases load
  obtain ⟨reply, _, correct, outcome, run⟩ :=
    get [] (fun h => nomatch h) (fun _ => none)
  rw [page] at len empty run
  cases reply with
  | miss => cases correct
  | failed => cases correct
  | hit g =>
    obtain ⟨v, eq, value⟩ := correct
    have hit : some content = some v := eq
    cases hit
    have own := checked.2.2.2.2.1.owned
    obtain ⟨live, read⟩ := outcome.2.2 g rfl
    obtain ⟨_, _, _, _, _, history⟩ := live
    obtain ⟨_, _, _, _, _, _, _, _, pins⟩ := history
    have held := (pins 0).2.2.2.2
    refine ⟨s, g, created, (len _).mpr rfl, (empty _).mpr ?_,
      (run _).mpr rfl, read _ value 1, Owned.wrap g Point.transaction,
      (own.build _ _ _ _ _).mpr rfl, (own.read tb _ _ _ value _ _ held _).mpr rfl⟩
    simp [rows]

end Ordered
