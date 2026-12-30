-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveTableClient
import MoveStoreProof
import OrderedTreesProof

namespace MVCC.MoveTable
open Reclaim PublicMap TreeStorage TableBytes
open MoveGrants (plan)

variable {f : File} {h j : Work} {x y : MemoryOps.State} {a : Input}
  {t : Spec.View} {m : Reloc.Memory} {now id : Nat}

theorem support (small : f.size ≤ 2 ^ 32) : Reloc.Supported f.format :=
  ⟨small, (fun _ eq => by cases eq), fun _ eq => by cases eq⟩

theorem previous (found : a.view = some t) (valid : t.root.valid) :
    receiver f a.typed (before a) =
      let data := Reloc.header t.root a.sum.toNat t.rows.length
      if a.typed then Reloc.typed data else Reloc.tree f.format data := by
  simp only [receiver, before, found, Option.map_some, header, Option.getD, address valid]

theorem received (found : a.view = some t) (valid : t.root.valid)
    (reserved : MoveGrants.Reserved h.disk.arena.store x a.requests t.pages) :
    receiver f a.typed (after a) =
      let data := Reloc.headerAfter t.root a.sum.toNat t.rows.length (a.requests t.root)
      if a.typed then Reloc.typed data else Reloc.tree f.format data := by
  cases dest : a.requests t.root with
  | none =>
    rw [(Client.unchanged found dest).1, previous found valid]
    rfl
  | some q =>
    have live := (reserved.target t.root (.head _) q dest).1
    rw [Client.checksum found dest]
    simp only [receiver, Option.map_some, header, Option.getD, address live]
    rfl

theorem binding (found : a.view = some t)
    (result : Reloc.Result f.format (store h.disk.arena.store)
      (plan x a.requests) a.level t m) :
    TreeStorage.binding (after a)
      (some (Spec.relocate (Reloc.address (plan x a.requests) m) t)) := by
  cases request : a.requests t.root with
  | none =>
    rw [(Client.unchanged found request).1, before, found, Option.map_some]
    refine ⟨?_, BitVec.isLt _, rfl⟩
    change number t.root = number (Reloc.address (plan x a.requests) m t.root)
    rw [Reloc.address, Reloc.selected, result.root, ite_eq_left rfl]
    change number t.root = number ((a.requests t.root).getD t.root)
    rw [request]
    rfl
  | some p =>
    rw [Client.checksum found request]
    refine ⟨?_, by change 999 < 2 ^ 128; decide, rfl⟩
    change number p = number (Reloc.address (plan x a.requests) m t.root)
    rw [Reloc.address, Reloc.selected, result.root, ite_eq_left rfl]
    change number p = number ((a.requests t.root).getD t.root)
    rw [request]
    rfl

theorem moved {other} (found : a.view = some t)
    (held : Holds f.format h.disk.arena.store (before a) a.level (some t))
    (result : Reloc.Result f.format (store h.disk.arena.store)
      (plan x a.requests) a.level t m)
    (service : MoveStore.Service f h x other m j y) :
    Moved f h.disk.arena.store (before a) j.disk.arena.store (after a) := by
  have images := (MoveStore.law _ _ _ _ _ _ _ service).2.1
  refine .inr ⟨_, _, _, _, _,
    ⟨held.1, held.2.1, (OrderedTrees.valid held).2, fun _ _ _ _ => rfl⟩,
    result, binding found result, ?_⟩
  intro view eq p member
  cases Option.some.inj eq
  let addr := Reloc.address (plan x a.requests) m
  have included : p ∈ t.pages.map addr := by
    rw [Spec.View.pages, List.map_cons]
    exact member
  obtain ⟨old, live, rfl⟩ := List.mem_map.mp included
  exact images _ (result.moved _ live).1

theorem run (checked : Reloc.Decode.Correct MoveMir.program)
    (ok : Sound (api f).config now id h) (link : MemoryOps.Aligned (api f).config h x)
    (legal : Legal f h x a) :
    Reloc.Decode.Ensures MoveMir.program .bytes (plan x a.requests)
      (if a.typed then .typed else .untyped)
      [receiver f a.typed (before a), .map] (Reloc.initial (store h.disk.arena.store))
      (Reloc.changed (destination a)) (receiver f a.typed (after a))
      (fun m => ∀ t, a.view = some t →
        Reloc.Result f.format (store h.disk.arena.store) (plan x a.requests)
          a.level t m) := by
  have matchesBytes : Reloc.Matches .bytes f.format := ⟨rfl, rfl⟩
  have shape := support (f := f) legal.1
  let requests := plan x a.requests
  cases eq : a.view with
  | none =>
    have empty := checked.2.1 .bytes requests _ (store h.disk.arena.store) shape
    rw [before, destination, after, eq]
    cases a.typed with
    | false =>
      refine ⟨empty.1.1, ?_⟩
      intro v a m call
      let ⟨ret, recv, _⟩ := empty.1.2 _ _ _ call
      exact ⟨ret, recv, fun _ miss => by cases miss⟩
    | true =>
      refine ⟨(empty.2 matchesBytes).1, ?_⟩
      intro v a m call
      let ⟨ret, recv, _⟩ := (empty.2 matchesBytes).2 _ _ _ call
      exact ⟨ret, recv, fun _ miss => by cases miss⟩
  | some t =>
    have held := legal.2.1
    rw [eq] at held
    have valid := (rootFacts held.2.1).1
    have reservation := legal.2.2 t eq
    have grant := (MoveGrants.law _ _ _ _ _ _ _ _ _ ok link held reservation).1
    have captures := checked.2.2 .bytes _ _ _ _ _ shape held.2.1 grant held.2.2 a.sum
    rw [previous eq valid, received eq valid reservation, destination, eq]
    cases a.typed with
    | false =>
      refine ⟨captures.2.1.1, ?_⟩
      intro v a m call
      let ⟨ret, recv, move⟩ := captures.2.1.2 _ _ _ call
      exact ⟨ret, recv, fun _ same => by cases same; exact move⟩
    | true =>
      refine ⟨(captures.2.2 matchesBytes).1, ?_⟩
      intro v a m call
      let ⟨ret, recv, move⟩ := (captures.2.2 matchesBytes).2 _ _ _ call
      exact ⟨ret, recv, fun _ same => by cases same; exact move⟩

theorem law (prod : Ordered.Production) : Law := by
  intro f now id h x a ok link legal
  have calls := run prod.2.2.1.2.2.2 ok link legal
  obtain ⟨m, call⟩ := calls.1
  refine ⟨⟨_, _, m, call⟩, ?_⟩
  intro ret recv m observed
  obtain ⟨value, header, result⟩ := calls.2 ret recv m observed
  refine ⟨value, header, ?_, ?_⟩
  · intro t eq
    have good := legal.2.1
    rw [eq] at good
    have moved := result t eq
    exact ⟨moved, (prod.2.2.2.2.2.2.2 f.layout).moved _ _ _ _ _ moved good.2.2⟩
  · intro other j y service
    refine ⟨(MoveStore.law _ _ _ _ _ _ _ service).1, ?_⟩
    cases eq : a.view with
    | none => rw [before, after, eq]; exact .inl ⟨rfl, rfl⟩
    | some t =>
      have held := legal.2.1
      rw [eq] at held
      exact moved eq held (result t eq) service

end MVCC.MoveTable
