-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RestoreRowsClient

namespace MVCC.RestoreRows
open Reclaim Isolation Isolation.Driver

variable {M : Type} {x : World M} {s : Unpersisted.State} {base : Nat}
  {rs : List Row} {keys : List Nat}

theorem Index.disk (idx : Index x s base rs keys) (p : Nat) :
    p ∈ persisted base rs ↔ ∃ a, x.disk.journal p = some a ∧
      a.family = .data ∧ base < a.born ∧ a.born ≤ x.window.durable := by
  rw [persisted, List.mem_flatMap]
  constructor
  · rintro ⟨r, hit, mem⟩
    let ⟨row, later⟩ := List.mem_filter.mp hit
    have lo := of_decide_eq_true later
    let ⟨hi, a, entry, data, born⟩ :=
      (idx.records p r.key.id lo).mp ⟨r.key.part, r, row, rfl, mem⟩
    exact ⟨a, entry, data, born.symm ▸ lo, born.symm ▸ hi⟩
  · rintro ⟨a, entry, data, lo, hi⟩
    let ⟨_, r, row, key, hit⟩ :=
      (idx.records p a.born lo).mpr ⟨hi, a, entry, data, rfl⟩
    exact ⟨r, List.mem_filter.mpr ⟨row, by rw [key]; exact decide_eq_true lo⟩, hit⟩

theorem Index.memory (idx : Index x s base rs keys)
    (m : Unpersisted.Matches x.window.durable x.disk s) (p : Nat) :
    p ∈ pending base s keys ↔ ∃ a, x.disk.journal p = some a ∧
      a.family = .data ∧ base < a.born ∧ x.window.durable < a.born := by
  rw [pending, List.mem_flatMap]
  constructor
  · rintro ⟨id, later, hit⟩
    let ⟨set, a, entry, data, born⟩ := m.stored p id ((m.index id p).mp hit)
    let ⟨b, old, high⟩ := (m.hit p).mp set
    have eq := Option.some.inj (old.symm.trans entry)
    subst b
    exact ⟨a, entry, data, born.symm ▸ of_decide_eq_true (List.mem_filter.mp later).2,
      high⟩
  · rintro ⟨a, entry, data, lo, hi⟩
    have mem := (m.index _ p).mpr (idx.tracked p a entry data lo hi)
    have existsKey := (idx.entries a.born lo).mpr fun e =>
      List.not_mem_nil (e ▸ mem)
    exact ⟨a.born, List.mem_filter.mpr ⟨existsKey, decide_eq_true lo⟩, mem⟩

theorem Index.once (idx : Index x s base rs keys)
    (m : Unpersisted.Matches x.window.durable x.disk s) :
    (persisted base rs ++ pending base s keys).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · have once := (QueueIndex.ordered _ _ _ idx.ordered).1.unique
    let ⟨row, distinct⟩ := List.pairwise_flatMap.mp once
    exact List.pairwise_flatMap.mpr
      ⟨fun r h => row r (List.mem_filter.mp h).1, distinct.filter _⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => m.once i, List.Pairwise.imp ?_ (idx.range.filter _)⟩
    intro i j lt p left q right eq
    subst q
    have same := ((m.index i p).mp left).symm.trans ((m.index j p).mp right)
    exact (Nat.ne_of_lt lt) (Option.some.inj same)
  · intro p left q right eq
    subst q
    let ⟨a, old, _, _, le⟩ := (idx.disk p).mp left
    let ⟨b, entry, _, _, high⟩ := (idx.memory m p).mp right
    have same := Option.some.inj (old.symm.trans entry)
    subst b
    exact Nat.not_le_of_lt high le

theorem law : Law := by
  intro M api x s base ps ok link copy
  let ⟨file, rs, keys, load, idx, result⟩ := copy
  rw [read, load, Option.map_some] at result
  have eq := Option.some.inj result
  subst ps
  have m := link.aligned.recent
  have iff (p : Nat) :
      p ∈ persisted base rs ++ pending base s.pending keys ↔
      base < x.now ∧ ∃ a, x.disk.journal p = some a ∧ a.family = .data ∧
        base < a.born := by
    rw [List.mem_append, idx.disk, idx.memory m]
    constructor
    · intro hit
      cases hit with
      | inl v | inr v =>
        let ⟨a, entry, data, lo, _⟩ := v
        exact ⟨Nat.lt_of_lt_of_le lo (ok.sound.inventory.2 p a entry).2.1,
          a, entry, data, lo⟩
    · rintro ⟨_, a, entry, data, lo⟩
      cases Nat.lt_or_ge x.window.durable a.born with
      | inl gt => exact .inr ⟨a, entry, data, lo, gt⟩
      | inr le => exact .inl ⟨a, entry, data, lo, le⟩
  refine ⟨idx.once m, ?_, iff⟩
  intro p hit
  let ⟨_, _, entry, _⟩ := (iff p).mp hit
  let ⟨_, shards⟩ := link.aligned.memory.shards
  change Shards.has s.alloc.privateSet p = false
  cases test : Shards.has s.alloc.privateSet p with
  | false => rfl
  | true =>
    have own := List.contains_iff_mem.mp ((shards.shardHas p).symm.trans test)
    rw [World.disk, (ok.sound.privatePages p own).2] at entry
    cases entry

end MVCC.RestoreRows
