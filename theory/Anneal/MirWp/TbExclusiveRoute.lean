-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbExclusivePath

@[expose] public section

namespace Anneal.MirWp.ReadTree
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


namespace Exclusive
open Anneal.MirWp.ReadState

variable {tree tr : Tree} {r t p q : Nat} {F : Nat → Prop}

def Permit (tree : Tree) (F : Nat → Prop) (ev : MiriTraversalEvent) :=
  Known tree ev.tag ∧ (ev.rel = .localAccess → F ev.tag) ∧
    (ev.rel = .foreignAccess → ¬F ev.tag)

def Route (tree : Tree) (t : Nat) (F : Nat → Prop) :=
  ∀ seg kind mode, Every (Permit tree F)
    ((miriTraverseSegmentEvents tree seg t kind mode).drop 1)

theorem route_root (h : Topology r tree) : Route tree r (fun i => i = r) := by
  intro seg kind mode e mem
  let ⟨known,rel,ne⟩ := h.rootEvents seg kind mode e mem
  exact ⟨known, (fun eq => by rw [rel] at eq; cases eq), fun _ => ne⟩

private theorem Forest.route (forest : Forest r tree tr t)
    (ancestors : Every (fun i => Known tr i ∧ F i) (miriAncestorPath tr t))
    (old : ∀ x, Branch r tree x → Known tr x ∧ ¬F x) :
    Route tr t F := by
  intro seg kind mode
  have all : Every (Permit tr F) (miriTraverseSegmentEvents tr seg t kind mode) := by
    unfold miriTraverseSegmentEvents
    refine Every.append (ancestors.map ?_) ?_
    · intro x hx
      exact ⟨hx.1, fun _ => hx.2, fun eq => by cases eq⟩
    · refine (forest.roots mode).fold (inv := Every (Permit tr F)) .nil ?_
      intro acc x valid child
      apply valid.append
      let inv := fun (visit : Nat → List MiriTraversalEvent) =>
        ∀ i, Branch r tree i → Every (Permit tr F) (visit i)
      unfold miriForeignPostorder
      refine iterate (inv := inv) (fun _ _ => .nil) ?_ _ x child
      intro k visit ih i hi
      dsimp only
      cases miriNatListMem i (miriSkippedForeignNodes seg kind) with
      | true => exact .nil
      | false =>
        have out := old i hi
        refine Every.append ?_ (.cons ⟨out.1, (fun eq => by cases eq), fun _ => out.2⟩ .nil)
        refine (forest.below i hi).reverse.fold (inv := Every (Permit tr F)) .nil ?_
        intro xs y prev item
        exact prev.append (ih y item)
  have drop : ∀ es, Every (Permit tr F) es → Every (Permit tr F) (es.drop 1) := by
    intro es ok
    cases es with
    | nil => exact .nil
    | cons x xs => exact fun e mem => ok _ (.tail x mem)
  exact drop _ all

theorem route_one (h : Topology r tree) (fresh : ¬Known tree p) :
    Route (miriInsertChildTopo tree r p) p (fun i => i = p ∨ i = r) := by
  refine (forest_one h fresh).route ?_ ?_
  · rw [path_one h fresh]
    exact .cons ⟨new_known tree r p,.inl rfl⟩ (.cons ⟨h.known.old r p,.inr rfl⟩ .nil)
  · intro x hx
    refine ⟨hx.1.old r p,?_⟩
    intro item
    cases item with
    | inl eq => exact fresh (eq ▸ hx.1)
    | inr eq => exact hx.2 eq

theorem route_two (h : Topology r tree) (fresh : ¬Known tree p)
    (other : ¬Known (miriInsertChildTopo tree r p) q) :
    Route (miriInsertChildTopo (miriInsertChildTopo tree r p) p q) q
      (fun i => i = q ∨ i = p ∨ i = r) := by
  refine (forest_two h fresh other).route ?_ ?_
  · rw [path_two h fresh other]
    exact .cons ⟨new_known _ p q,.inl rfl⟩
      (.cons ⟨(new_known tree r p).old p q,.inr (.inl rfl)⟩
        (.cons ⟨(h.known.old r p).old p q,.inr (.inr rfl)⟩ .nil))
  · intro x hx
    refine ⟨(hx.1.old r p).old p q,?_⟩
    intro item
    cases item with
    | inl eq => exact other (eq ▸ hx.1.old r p)
    | inr old =>
      cases old with
      | inl eq => exact fresh (eq ▸ hx.1)
      | inr eq => exact hx.2 eq

end Exclusive
end Anneal.MirWp.ReadTree
