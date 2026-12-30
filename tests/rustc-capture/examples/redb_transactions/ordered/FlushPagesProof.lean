-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushPagesClient
import QueueJournalProof
import SweepRecordsProof
import PageScopeProof
import SystemSplitProof

namespace MVCC.FlushPages
open Reclaim Isolation PublicMap TreeStorage
open GuardOps (State)

variable {f : File} {x : State} {w : Draft Rows} {s out : ServiceOps.State}
  {table : Root} {m : Durability} {b : Flush}

theorem Other.reach {s : Store} {r i p} (hit : Other f s r table i p) :
    Reach (api f).config.links s (seed r) p := by
  refine ⟨i, ?_⟩
  induction hit with
  | extra parent bytes edge => exact .child parent bytes (.inr (.inr edge))
  | sibling parent bytes edge _ => exact .child parent bytes (.inr (.inl ⟨rfl, rfl, edge⟩))
  | child _ bytes edge ih => exact .child ih bytes edge

theorem flags (rows : QueueJournal.Sent x b out (.normal m)) (p : Nat) :
    b.released p = true ↔ p ∈ out.alloc.deferred ∨ p ∈ out.alloc.metadata := by
  cases rows with
  | durable _ _ eq log _ _ => rw [← eq]; exact log.recorded p
  | deferred _ _ eq log _ _ => rw [← eq]; exact log.recorded p

theorem path {i p} (hit : Visit (api f).config.links x.store (seed w.version.user.root) i p) :
    DraftPages.On f x.work w.version.user.root p ∨ DraftPages.On f x.work table p ∨
      Other f x.store w.version.user.root table i p := by
  induction hit with
  | root entry => exact .inl ⟨_, .root entry⟩
  | @child role parent raw next q seen bytes edge ih =>
    cases edge with
    | inl branch =>
      rcases ih with dir | tree | other
      · obtain ⟨k, visit⟩ := dir
        exact .inl ⟨k, .child visit bytes ⟨rfl, branch.2⟩⟩
      · obtain ⟨k, visit⟩ := tree
        exact .inr (.inl ⟨k, .child visit bytes ⟨rfl, branch.2⟩⟩)
      · exact .inr (.inr (.child other bytes (.inl branch)))
    | inr jump =>
      refine .inr ?_
      cases jump with
      | inr extra => exact .inr (.extra seen bytes extra)
      | inl leaf =>
        obtain ⟨rfl, rfl, descriptor⟩ := leaf
        cases table with
        | none =>
          exact .inr (.sibling seen bytes descriptor (by intro bad; obtain ⟨_, bad, _⟩ := bad; cases bad))
        | some tree =>
          cases Nat.decEq tree.page q with
          | isTrue eq => exact .inl ⟨_, .root ⟨tree, rfl, eq⟩⟩
          | isFalse ne =>
            refine .inr (.sibling seen bytes descriptor ?_)
            intro bad
            obtain ⟨_, eq, hit⟩ := bad
            cases eq
            exact ne hit

theorem splitPath {i p}
    (hit : Visit (api f).config.links x.store (seed w.version.user.root) i p) :
    DraftPages.On f x.work w.version.user.root p ∨
      DraftPages.On f x.work table p ∨ ∃ k, Other f x.store w.version.user.root table k p :=
  (path (table := table) hit).imp_right (Or.imp_right (fun h => ⟨i, h⟩))

theorem mem {idx : Index} {p : Nat} (loaded : Loaded f x w table idx)
    (here : DraftPages.On f x.work w.version.user.root p ∨
      DraftPages.On f x.work table p ∨ ∃ k, Other f x.store w.version.user.root table k p) :
    p ∈ idx.pages := by
  rw [Index.pages, List.mem_append]
  rcases here with dir | tree | ⟨k, other⟩
  · obtain ⟨_, held⟩ := loaded.directory
    obtain ⟨q, has, eq⟩ := ((PageScope.law _ _ _ _ _ held).2.2.2.2 _).mp dir
    exact .inl (List.mem_map.mpr ⟨q, List.mem_append_left _ has, eq⟩)
  · obtain ⟨_, held⟩ := loaded.selected
    obtain ⟨q, has, eq⟩ := ((PageScope.law _ _ _ _ _ held).2.2.2.2 _).mp tree
    exact .inl (List.mem_map.mpr ⟨q, List.mem_append_right _ has, eq⟩)
  · exact .inr (loaded.other k p other).1

theorem marked {idx : Index} {p : Nat} (present : p ∈ idx.pages) (raw : Flush) :
    (idx.label raw).owner p = .data :=
  ite_eq_left (List.contains_iff_mem.mpr present)

theorem kept {idx : Index} {p : Nat} (present : p ∈ idx.pages)
    (t : MemoryOps.State) (done : idx.clear t = true) :
    p ∉ t.deferred ∧ p ∉ t.metadata := by
  have apart : p ∉ t.deferred ++ t.metadata := by
    intro bad
    have absent := List.all_eq_true.mp done p bad
    change (!idx.pages.contains p) = true at absent
    rw [List.contains_iff_mem.mpr present] at absent
    cases absent
  exact ⟨fun h => apart (List.mem_append_left _ h), fun h => apart (List.mem_append_right _ h)⟩

theorem law : Law := by
  intro f x w table idx loaded
  constructor
  · intro p hit
    obtain ⟨i, visit⟩ := hit
    have here := splitPath (table := table) visit
    have present := mem loaded here
    exact ⟨here, present, marked present, kept present⟩
  intro s m b out log batch
  refine ⟨flags (b := idx.label b) batch.rows, ?_⟩
  intro saved
  refine ⟨(SweepRecords.seen batch.scan).supplied, SystemSplit.operations batch.operations,
    ⟨?_, batch.system, fun h => by cases h⟩, batch.rows⟩
  intro p hit
  obtain ⟨i, visit⟩ := hit
  have here := splitPath (table := table) visit
  have present := mem loaded here
  have detached := kept present _ batch.clear
  have live : b.released p = false := by
    cases eq : b.released p with
    | false => rfl
    | true => exact False.elim (((flags batch.rows p).mp eq).elim detached.1 detached.2)
  have fromRoot : p ∈ x.work.ledger.members ∨
      Reach (api f).config.links x.store (seed x.source.root) p := by
    rcases here with dir | tree | ⟨k, other⟩
    · exact saved.1 _ dir
    · exact saved.2 _ tree
    · exact (loaded.other k p other).2
  cases fromRoot with
  | inl own => exact .inl ⟨own, marked present b, live⟩
  | inr src => exact .inr ⟨live, src⟩

end MVCC.FlushPages
