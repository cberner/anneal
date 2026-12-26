-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbRootSegment
public import Anneal.MirWp.TbReadTransfer

@[expose] public section

namespace Anneal.MirWp.ReadTree
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


namespace Exclusive
open Anneal.MirWp.ReadState

/-!
The mutable environment of an iterator callback has a fresh two-level
loan each iteration. The old subtrees can contain disabled permissions.
All events there are foreign. Only the current loan and its ancestors
must accept local accesses.
-/

variable {r p q i : Nat} {tree : Tree}

private def extend (p q : Nat) (n : MiriTopoNode) :=
  if Nat.beq n.tag p then MiriTopoNode.mk n.tag n.parent (n.children ++ [q]) else n

private theorem node_new (tr : Tree) (p q : Nat) :
    miriFindTopoNode? q (miriInsertChildTopo tr p q) = some ⟨q,some p,[]⟩ := by
  unfold miriFindTopoNode? miriInsertChildTopo
  rw [fold_append,List.foldl]
  dsimp only
  rw [nat_beq_refl]
  rfl

private theorem node_old (tr : Tree) (p : Nat) (ne : i ≠ q) :
    miriFindTopoNode? i (miriInsertChildTopo tr p q) =
      (miriFindTopoNode? i tr).map (extend p q) := by
  let step := findStep MiriTopoNode.tag i
  have keep : ∀ xs : Tree, ∀ acc,
      (xs.map (extend p q)).foldl step (Option.map (extend p q) acc) =
        Option.map (extend p q) (xs.foldl step acc) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      rw [List.map_cons,List.foldl,List.foldl]
      have same : step (Option.map (extend p q) acc) (extend p q x) =
          Option.map (extend p q) (step acc x) := by
        have tag : (extend p q x).tag = x.tag := by
          unfold extend
          cases Nat.beq x.tag p <;> rfl
        unfold step findStep
        rw [tag]
        cases Nat.beq x.tag i <;> rfl
      rw [same,ih]
  change ((tr.map (extend p q)) ++ [MiriTopoNode.mk q (some p) []]).foldl step none = _
  rw [fold_append,List.foldl]
  unfold step findStep
  dsimp only
  rw [no_beq (Ne.symm ne)]
  exact keep tr none

private theorem children_old (p : Nat) (h : Known tree i) (fresh : ¬Known tree q) (ne : i ≠ p) :
    miriChildrenOfTag i (miriInsertChildTopo tree p q) = miriChildrenOfTag i tree := by
  let ⟨n,hit⟩ := h.found
  have same := (find_sound (key := MiriTopoNode.tag) (xs := tree) (t := i) hit).2
  unfold miriChildrenOfTag
  rw [node_old tree p (show i ≠ q from fun eq => fresh (eq ▸ h)),hit]
  simp only [Option.map,extend]
  rw [same,no_beq ne]
  rfl

private theorem children_add (h : Known tree p) (fresh : ¬Known tree q) :
    miriChildrenOfTag p (miriInsertChildTopo tree p q) = miriChildrenOfTag p tree ++ [q] := by
  let ⟨n,hit⟩ := h.found
  have same := (find_sound (key := MiriTopoNode.tag) (xs := tree) (t := p) hit).2
  unfold miriChildrenOfTag
  rw [node_old tree p (show p ≠ q from fun eq => fresh (eq ▸ h)),hit]
  simp only [Option.map,extend]
  rw [same,nat_beq_refl]
  rfl

private theorem children_new (tr : Tree) (p q : Nat) :
    miriChildrenOfTag q (miriInsertChildTopo tr p q) = [] := by
  unfold miriChildrenOfTag
  rw [node_new]

private def next (tr : Tree) (_ : Nat) (acc : List Nat × Option Nat) :=
  match acc.2 with
  | none => acc
  | some cur =>
    match miriFindTopoNode? cur tr with
    | none => (cur :: acc.1, none)
    | some n => (cur :: acc.1, n.parent)

private theorem path {n : Nat} {xs : List Nat} {t : Nat} (k : Nat)
    (size : tree.length = k + n)
    (stop : natFold ([],some t) (next tree) n = (xs, none)) :
    miriAncestorPath tree t = xs.reverse := by
  have done (u : Nat) : natFold ([],some t) (next tree) (u+n) = (xs,none) := by
    induction u with
    | zero => rw [Nat.zero_add]; exact stop
    | succ u ih =>
      rw [Nat.succ_add]
      change next tree (u+n) (natFold ([],some t) (next tree) (u+n)) = _
      rw [ih]
      rfl
  let pair := natFold ([],some t) (next tree) tree.length
  change (match pair.2 with | none => pair.1 | some rem => rem :: pair.1).reverse = _
  unfold pair
  rw [size,done k]

private theorem add_len (tr : Tree) (p q : Nat) :
    (miriInsertChildTopo tr p q).length = tr.length + 1 := by
  unfold miriInsertChildTopo
  rw [List.length_append]
  change (tr.map (extend p q)).length + 1 = _
  induction tr with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

private theorem pos_len (h : Topology r tree) : ∃ k, tree.length = k + 1 := by
  cases tree with
  | nil => have bad := h.known; cases bad
  | cons x xs => exact ⟨xs.length,rfl⟩

private theorem root_node (h : Topology r tree) :
    ∃ n, miriFindTopoNode? r tree = some n ∧ n.parent = none := by
  let ⟨n,found⟩ := h.known.found
  let ⟨mem,same⟩ := find_sound (key := MiriTopoNode.tag) (t := r) (xs := tree) found
  exact ⟨_,found,root_nodes h _ mem same⟩

theorem path_one (h : Topology r tree) (fresh : ¬Known tree p) :
    miriAncestorPath (miriInsertChildTopo tree r p) p = [p,r] := by
  let ⟨k,sz⟩ := pos_len h
  let ⟨n,get,par⟩ := root_node (h.child h.known fresh)
  refine path (xs := [r,p]) (n := 2) k ?_ ?_
  · rw [add_len,sz]
  · let tr := miriInsertChildTopo tree r p
    change next tr 1 (next tr 0 ([],some p)) = _
    unfold tr next
    dsimp only
    rw [node_new]
    dsimp only
    rw [get]
    exact congrArg (fun u => ([r,p],u)) par

theorem path_two (h : Topology r tree) (fresh : ¬Known tree p)
    (other : ¬Known (miriInsertChildTopo tree r p) q) :
    miriAncestorPath (miriInsertChildTopo (miriInsertChildTopo tree r p) p q) q = [q,p,r] := by
  let ⟨k,sz⟩ := pos_len h
  have old := new_known tree r p
  let ⟨n,get,par⟩ := root_node ((h.child h.known fresh).child old other)
  refine path (xs := [r,p,q]) (n := 3) k ?_ ?_
  · rw [add_len,add_len,sz]
  · let tr := miriInsertChildTopo (miriInsertChildTopo tree r p) p q
    change next tr 2 (next tr 1 (next tr 0 ([],some q))) = _
    unfold tr next
    dsimp only
    rw [node_new]
    dsimp only
    rw [node_old _ p (show p ≠ q from fun eq => other (eq ▸ old)),node_new]
    have link : Option.map (extend p q) (some ⟨p,some r,[]⟩) = some ⟨p,some r,[q]⟩ := by
      change Option.some (extend p q ⟨p,some r,[]⟩) = _
      unfold extend
      dsimp only
      rw [nat_beq_refl]
      rfl
    rw [link]
    change next tr 2 ([p,q],some r) = _
    unfold tr next
    dsimp only
    rw [get]
    exact congrArg (fun u => ([r,p,q],u)) par

private theorem reverse_last (xs : List Nat) (x : Nat) : (xs ++ [x]).reverse = x :: xs.reverse := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    change (y :: (ys ++ [x])).reverse = _
    rw [List.reverse_cons,ih,List.reverse_cons]
    rfl

private theorem filter_tail (xs : List Nat) (i : Nat) :
    filterOutOpt (some i) (i :: xs) = filterOutOpt (some i) xs := by
  unfold filterOutOpt
  rw [List.foldl]
  dsimp only
  rw [nat_beq_refl]
  rfl

def Branch (r : Nat) (tree : Tree) (t : Nat) := Known tree t ∧ t ≠ r

structure Forest (r : Nat) (base tr : Tree) (t : Nat) : Prop where
  roots : ∀ mode, Every (Branch r base)
    (miriInitialForeignRoots tr (miriAncestorPath tr t) mode)
  below : ∀ x, Branch r base x → Every (Branch r base) (miriChildrenOfTag x tr)

private theorem siblings (h : Topology r tree) (p : Nat) :
    Every (Branch r tree)
      (filterOutOpt (some p) ((miriChildrenOfTag r tree) ++ [p]).reverse) := by
  rw [reverse_last,filter_tail]
  unfold filterOutOpt
  refine (h.kids r).reverse.fold (inv := Every (Branch r tree)) .nil ?_
  intro xs x prev child
  dsimp only
  cases Nat.beq x p with
  | true => exact prev
  | false => exact prev.append (.cons child .nil)

theorem forest_one (h : Topology r tree) (fresh : ¬Known tree p) :
    Forest r tree (miriInsertChildTopo tree r p) p := by
  constructor
  · intro mode
    rw [path_one h fresh]
    unfold miriInitialForeignRoots
    simp only [List.foldl]
    rw [children_new,children_add h.known fresh]
    cases mode <;> exact siblings h p
  · intro x hx
    rw [children_old r hx.1 fresh hx.2]
    exact h.kids x

theorem forest_two (h : Topology r tree) (fresh : ¬Known tree p)
    (other : ¬Known (miriInsertChildTopo tree r p) q) :
    Forest r tree (miriInsertChildTopo (miriInsertChildTopo tree r p) p q) q := by
  constructor
  · intro mode
    rw [path_two h fresh other]
    unfold miriInitialForeignRoots
    simp only [List.foldl]
    have ne : r ≠ p := fun eq => fresh (eq ▸ h.known)
    rw [children_new,children_add (new_known tree r p) other,children_new,
        children_old p (h.known.old r p) other ne,children_add h.known fresh]
    have none : filterOutOpt (some q) [q] = [] := filter_tail [] q
    cases mode <;>
      change Every (Branch r tree)
        (([] ++ filterOutOpt (some q) [q]) ++
          filterOutOpt (some p) ((miriChildrenOfTag r tree) ++ [p]).reverse) <;>
      rw [none] <;> exact siblings h p
  · intro x hx
    have ne : x ≠ p := fun eq => fresh (eq ▸ hx.1)
    rw [children_old p (hx.1.old r p) other ne,children_old r hx.1 fresh hx.2]
    exact h.kids x

end Exclusive
end Anneal.MirWp.ReadTree
