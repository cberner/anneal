-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageCarry

namespace MVCC.DraftPages
open PublicMap Reclaim Isolation TableBytes
open MoveGrants (plan)
open MoveTable (before after Legal Successful)
open TreeStorage (Holds)

variable {f : File} {source : Root} {h j : Work} {x y : MemoryOps.State}
  {a : MoveTable.Input} {ret recv : Reloc.Data} {m : Reloc.Memory} {now id : Nat}

-- A physical relocation either retains a page of the previous tree
-- or targets an extent reserved by this very writer. The new tree's
-- reachability follows from M3's result at the returned addresses.
theorem target {t : Spec.View} (seen : a.view = some t)
    (ok : Sound (api f).config now id h) (link : MemoryOps.Aligned (api f).config h x)
    (legal : Legal f h x a) (src : From f source h (before a))
    (run : Forward f source h j)
    (result : Reloc.Result f.format (store h.disk.arena.store)
      (plan x a.requests) a.level t m)
    (images : ∀ p : Spec.Page, p.valid → store j.disk.arena.store p = Reloc.store m p) :
    From f source j (after a) := by
  have old := legal.2.1
  rw [seen] at old
  have reserved := legal.2.2 _ seen
  have allowed := (MoveGrants.law _ _ _ _ _ _ _ _ _ ok link old reserved).2
  let addr := Reloc.address (plan x a.requests) m
  have changed : PublicMap.Image f j.disk.arena.store (after a) (Reloc.store m)
      a.level (some (Spec.relocate addr t)) := by
    refine ⟨MoveTable.binding seen result, result.valid, (OrderedTrees.valid old).2, ?_⟩
    intro u eq p member
    cases Option.some.inj eq
    have map : p ∈ t.pages.map addr := by
      rw [Spec.View.pages, List.map_cons]
      exact member
    obtain ⟨q, live, rfl⟩ := List.mem_map.mp map
    exact images _ (result.moved _ live).1
  have held := changed.holds
  have out : OrderedTrees.Directory f j.disk.arena.store (after a) := ⟨_, _, held⟩
  apply src.step run out
  intro p visit
  obtain ⟨q, member, rfl⟩ := (PageScope.within held).mp visit
  have map : q ∈ t.pages.map addr := by
    rw [Spec.View.pages, List.map_cons]
    exact member
  obtain ⟨oldPage, hit, rfl⟩ := List.mem_map.mp map
  have prior := (TreeStorage.reached old _ hit).1
  unfold addr Reloc.address at visit ⊢
  cases chosen : Reloc.selected (plan x a.requests) m oldPage with
  | none => exact .inr prior
  | some q =>
    have dest : a.requests oldPage = some q := by
      rw [Reloc.selected] at chosen
      split at chosen
      · exact chosen
      · cases chosen
    obtain ⟨valid, _, privatePage, _⟩ := reserved.target oldPage hit q dest
    have granted := (allowed q valid).mp (Bool.and_eq_true_iff.mpr
      ⟨(MoveGrants.recognized q).mpr valid, privatePage⟩)
    rw [chosen] at visit
    exact .inl (run.privatePages _ (fun _ => granted) (On.live out visit))

theorem moved {other} (ok : Sound (api f).config now id h)
    (link : MemoryOps.Aligned (api f).config h x)
    (legal : Legal f h x a) (src : From f source h (before a))
    (run : Forward f source h j) (done : Successful f h x a ret recv m)
    (service : MoveStore.Service f h x other m j y) : From f source j (after a) := by
  cases seen : a.view with
  | none =>
    have empty : after a = none := by rw [after, seen]; rfl
    rw [empty]
    exact fun p path => False.elim (vacant path)
  | some t =>
    exact target seen ok link legal src run (done.2.2.1 t seen).1
      (MoveStore.law _ _ _ _ _ _ _ service).2.1

end MVCC.DraftPages
