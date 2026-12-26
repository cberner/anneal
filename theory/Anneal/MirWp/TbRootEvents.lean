-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadState

@[expose] public section

namespace Anneal.MirWp.ReadTree
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


/-!
The write for deallocation is local at the root and foreign for all
descendants. A frozen descendant can become disabled, but the write
cannot fault on it once the loan's protector is out of scope.
-/

variable {r n t : Nat} {tree : Tree} {es : List MiriTagEntry}

theorem root_nodes (h : Topology r tree) :
    Every (fun node : MiriTopoNode => node.tag = r → node.parent = none) tree := by
  induction h with
  | root => exact .cons (fun _ => rfl) .nil
  | @child tr p c prev registered fresh ih =>
    unfold miriInsertChildTopo
    refine Every.append (ih.map ?_) (.cons ?_ .nil)
    · intro x good
      cases Nat.beq x.tag p <;> exact good
    · intro eq
      change c = r at eq
      exact False.elim (fresh (eq.symm ▸ prev.known))

theorem Topology.rootPath (h : Topology r tree) : miriAncestorPath tree r = [r] := by
  let ⟨node,found⟩ := h.known.found
  let ⟨mem,same⟩ := find_sound (key := MiriTopoNode.tag) (t := r) (xs := tree) found
  have parent := root_nodes h node mem same
  let step := fun (_ : Nat) (acc : List Nat × Option Nat) =>
    match acc.2 with
    | none => acc
    | some cur =>
      match miriFindTopoNode? cur tree with
      | none => (cur :: acc.1, none)
      | some x => (cur :: acc.1, x.parent)
  have loop (k : Nat) : natFold ([],some r) step (k+1) = ([r],none) := by
    induction k with
    | zero =>
      change step 0 ([],some r) = _
      dsimp only [step]
      rw [found]
      exact congrArg (fun p => ([r],p)) parent
    | succ k ih =>
      change step (k+1) (natFold ([],some r) step (k+1)) = _
      rw [ih]
  let pair := natFold ([],some r) step tree.length
  change (match pair.2 with | none => pair.1 | some rem => rem :: pair.1).reverse = _
  unfold pair
  cases tree.length with
  | zero => rfl
  | succ k => rw [loop k]; rfl

private def foreignEvent (e : MiriTraversalEvent) := e.rel = .foreignAccess

private theorem external_nodes (tree : Tree) (skip : List Nat) (t : Nat) :
    Every foreignEvent (miriForeignPostorder tree skip t) := by
  let step := fun (_ : Nat) (visit : Nat → List MiriTraversalEvent) (i : Nat) =>
    if miriNatListMem i skip then []
    else
      (miriChildrenOfTag i tree).reverse.foldl (fun acc c => acc ++ visit c) [] ++
        [⟨i,.foreignAccess⟩]
  have ok (k i : Nat) : Every foreignEvent (natFold (fun _ => []) step k i) := by
    induction k generalizing i with
    | zero => exact .nil
    | succ k ih =>
      change Every foreignEvent (step k (natFold (fun _ => []) step k) i)
      unfold step
      cases miriNatListMem i skip with
      | true => exact .nil
      | false =>
        refine Every.append ?_ (.cons rfl .nil)
        exact fold_inv (inv := Every foreignEvent) .nil (fun _ c h => h.append (ih c))
  exact ok tree.length t

theorem Topology.rootEvents (h : Topology r tree) (seg : MiriSegment)
    (kind : MiriAccessKind) (mode : MiriVisitMode) :
    Every (fun e : MiriTraversalEvent => Known tree e.tag ∧ e.rel = .foreignAccess ∧ e.tag ≠ r)
      ((miriTraverseSegmentEvents tree seg r kind mode).drop 1) := by
  have all := traversal h h.known seg kind mode
  have rest : Every foreignEvent ((miriTraverseSegmentEvents tree seg r kind mode).drop 1) := by
    unfold miriTraverseSegmentEvents
    rw [h.rootPath]
    change Every foreignEvent ((miriInitialForeignRoots tree [r] mode).foldl
      (fun acc i => acc ++ miriForeignPostorder tree (miriSkippedForeignNodes seg kind) i) [])
    exact fold_inv (inv := Every foreignEvent) .nil (fun _ i ok => ok.append (external_nodes _ _ i))
  intro e mem
  have rel := rest e mem
  have incl (events : List MiriTraversalEvent) (member : e ∈ events.drop 1) :
      e ∈ events := by
    cases events with
    | nil => cases member
    | cons x xs => exact .tail _ member
  have item := all e (incl _ mem)
  exact ⟨item.1,rel,item.2 rel⟩

end Anneal.MirWp.ReadTree
