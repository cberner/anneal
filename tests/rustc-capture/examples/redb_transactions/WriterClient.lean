-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterProof
import ReadClient

namespace MVCC.Writers
open Anneal.Redb

-- Until the M3 production theorem for this pin discharges #171, each
-- successful insert, replacement or removal supplies Update. This is
-- the same comparison-equivalence as point lookup, including the old
-- binding and absent-key deletion. The directory relation is separate
-- because a table's root can differ from the database user root.
def contentsTable (ord : KeyOrder) : Table (Contents ord) :=
  ⟨equivalent ord, fun m k => lookup ord k m.entries⟩

variable {ord : KeyOrder} {db : Database (Contents ord)}

def mutation (k : Bytes) (v previous : Option Bytes) (after : Contents ord)
    (directory table system : Root) (pages : List Nat) : Change (Contents ord) :=
  ⟨.update k v previous, directory, after, system, pages, some table⟩

theorem update_iff (before after : Contents ord) (k : Bytes)
    (v previous : Option Bytes) (directory table system : Root) (pages : List Nat) :
    Correct (contentsTable ord) before
      (mutation k v previous after directory table system pages) ↔
      Update before after k v previous :=
  Iff.rfl

theorem grouped {before after final : Contents ord} {k v previous ps}
    (first : Update before after k v previous)
    (tail : Series (contentsTable ord) after ps final) :
    Series (contentsTable ord) before (⟨k, v, previous⟩ :: ps) final :=
  .cons first tail

theorem moved (before : Contents ord) (root system : Root) (pages : List Nat) :
    Correct (contentsTable ord) before ⟨.relocate, root, before, system, pages, none⟩ :=
  rfl

theorem restored (before : Contents ord) (s : Snapshot (Contents ord))
    (system : Root) (pages : List Nat) :
    Correct (contentsTable ord) before ⟨.restore s, s.root, s.data, system, pages, none⟩ :=
  ⟨rfl, rfl, rfl⟩

-- Commit the changed table and then abort an independent transaction.
-- Both the map and the directory root survive the latter, including
-- when the first version was published to the pending slot.
theorem commit_then_abort (k : Bytes) (v previous : Option Bytes)
    (after : Contents ord) (table root system : Root) (pages flushed : List Nat)
    (update : Update (latest db.header).user.data after k v previous)
    (mode : Durability) (kind : Cause) (how : Rollback)
    (later : Draft (Contents ord)) :
    let c := mutation k v previous after (latest db.header).user.root table system pages
    let d := edit (openWriter db) (start db) c
    let w := advance (start db) c
    let published := finish d (finishData w root flushed) (.installed mode false)
    let final := finish (openWriter published) later (.cancel kind how)
    Readers.acquire d.readers d.header =
      some (Readers.install db.readers (latest db.header).user) ∧
    (latest final.header).user.root = root ∧
    ∀ q, lookup ord q (latest final.header).user.data.entries =
      if equivalent ord q k then v else lookup ord q (latest db.header).user.data.entries := by
  intro c d w published final
  have run := batch db (contentsTable ord) [c] ⟨update, True.intro⟩
  have out := (run.2.2.2.2 root flushed (.installed mode false)).2
  rw [ite_eq_left (show writes (.installed mode false) = true from rfl)] at out
  exact ⟨run.2.2.1, out.1, out.2⟩

theorem post_commit (w : Draft (Contents ord)) (system : Root) (failed : Bool) :
    let d := finish db w (.epilogue system failed)
    let x := latest d.header
    x.user.id = w.version.user.id + 1 ∧ x.user.data = w.version.user.data ∧
    x.system = system ∧ durable d.header = w.version := by
  have h := (transition db w (.epilogue system failed)).2.2.2.2.2.2
  dsimp only at h ⊢
  rw [h.1]
  exact ⟨rfl, rfl, rfl, h.2.1⟩

end MVCC.Writers
