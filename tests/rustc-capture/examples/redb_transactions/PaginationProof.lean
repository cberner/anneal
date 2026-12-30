-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Operations
import WorldProof

namespace MVCC.Isolation
open Reclaim

variable {M : Type} {x : World M} {a : Api M} {s : Snapshot M}
  {part : Nat → Nat} {p : Nat} {v : Allocation}

theorem World.pageKey_id (w : World M) (i : Nat) (f : Family) (k : Key) :
    (w.pageKey i f k).id = k.id := by
  cases f with
  | system => rfl
  | data => rw [pageKey]; split <;> rfl

theorem World.pagination (w : World M) (part : Nat → Nat) (p : Nat) :
    (w.paginate part).disk.journal p = (w.disk.journal p).map (w.numbered (part p)) := rfl

theorem World.paginated (entry : x.disk.journal p = some v) (part : Nat → Nat) :
    (x.paginate part).disk.journal p = some (x.numbered (part p) v) := by
  rw [pagination, entry, Option.map_some]

theorem World.original (entry : (x.paginate part).disk.journal p = some v) :
    ∃ u, x.disk.journal p = some u ∧ x.numbered (part p) u = v := by
  rw [pagination] at entry
  exact Option.map_eq_some_iff.mp entry

theorem World.unchangedId {i : Nat} {k : Key} (retired : (x.numbered i v).retired = some k) :
    ∃ t, v.retired = some t ∧ t.id = k.id := by
  obtain ⟨t, old, rfl⟩ := Option.map_eq_some_iff.mp retired
  exact ⟨t, old, (x.pageKey_id _ _ _).symm⟩

theorem numberedImage {links view} (image : Image links x.disk view) :
    Image links (x.paginate part).disk view := by
  intro p path
  obtain ⟨v, entry, family, born, limit⟩ := image p path
  refine ⟨_, World.paginated entry _, family, born, ?_⟩
  intro k retired
  obtain ⟨t, old, eq⟩ := World.unchangedId retired
  rw [← eq]
  exact limit t old

theorem numberedSound (ok : Sound a.config x.now x.db.clock x.work) :
    Sound a.config x.now x.db.clock (x.paginate part).work := by
  refine ⟨⟨ok.inventory.1, ?_⟩, ?_, ok.epoch, ok.accurate, ok.transferred⟩
  · intro p v entry
    obtain ⟨u, old, rfl⟩ := World.original entry
    obtain ⟨live, born, post, span⟩ := ok.inventory.2 p u old
    refine ⟨live, born, post, ?_⟩
    intro k retired
    obtain ⟨t, record, eq⟩ := World.unchangedId retired
    rw [← eq]
    exact span t record
  · intro p mem
    have held := ok.privatePages p mem
    refine ⟨held.1, ?_⟩
    change (x.work.disk.journal p).map (x.numbered (part p)) = none
    rw [held.2, Option.map_none]

theorem numberedRegistration (r : Registered a x s) :
    Registered a (x.paginate part) s :=
  ⟨⟨r.backed.tree, numberedImage r.backed.image⟩, r.bound, r.pending⟩

theorem Valid.paginate (ok : Valid a x) (part : Nat → Nat) :
    Valid a (x.paginate part) := by
  refine ⟨numberedSound ok.sound, ok.readers, ok.saves, ok.tracked,
    numberedRegistration ok.current, numberedRegistration ok.base,
    fun t mem => numberedRegistration (ok.pins t mem), numberedImage ok.system,
    fun live => numberedImage (ok.localSystem live), ?_⟩
  intro w active
  have old := ok.writer w active
  exact ⟨old.issued, old.allocated, old.tree, old.fromPast,
    ⟨old.source.tree, numberedImage old.source.image⟩, old.origin⟩

end MVCC.Isolation
