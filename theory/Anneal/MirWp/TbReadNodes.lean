-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbBorrowRanges

@[expose] public section

namespace Anneal.MirWp.ReadTree

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.SharedBorrow

/-!
A Tree Borrows allocation under repeated shared accesses. Read and
release operations can visit ancestors, siblings and descendants of
the accessed tag. Only the root can be unique, and the traversal can
never reach it via a foreign event. No bound on the depth, number or
order of shared child tags is required.
-/

section Lists

variable {α β : Type} {P : α → Prop} {xs ys : List α}

def Every (P : α → Prop) (xs : List α) : Prop :=
  ∀ x, x ∈ xs → P x

theorem Every.nil : Every P [] := by intro x h; cases h

theorem Every.cons {x : α} (one : P x) (rest : Every P xs) : Every P (x :: xs) := by
  intro y h
  cases h with
  | head => exact one
  | tail _ t => exact rest y t

theorem Every.append (lhs : Every P xs) (rhs : Every P ys) : Every P (xs ++ ys) := by
  induction xs with
  | nil => exact rhs
  | cons x xs ih =>
    exact .cons (lhs _ (.head _)) (ih (fun y h => lhs y (.tail _ h)))

theorem Every.reverse (h : Every P xs) : Every P xs.reverse := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.reverse_cons]
    have tail := ih (fun y hy => h y (.tail _ hy))
    exact tail.append (.cons (h x (.head _)) .nil)

theorem Every.map {Q : β → Prop} {f : α → β} (h : Every P xs)
    (step : ∀ x, P x → Q (f x)) : Every Q (xs.map f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (step x (h x (.head _))) (ih (fun y hy => h y (.tail _ hy)))

theorem Every.fold (h : Every P xs) {f : β → α → β} {s : β} {inv : β → Prop}
    (init : inv s) (step : ∀ y x, inv y → P x → inv (f y x)) : inv (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact init
  | cons x xs ih =>
    exact ih (fun y hy => h y (.tail _ hy)) (step _ _ init (h x (.head _)))

theorem fold_inv {f : β → α → β} {s : β} {inv : β → Prop}
    (init : inv s) (step : ∀ y x, inv y → inv (f y x)) :
    inv (xs.foldl f s) :=
  Every.fold (P := fun _ => True) (fun _ _ => True.intro) init (fun y x hy _ => step y x hy)

theorem iterate {f : Nat → α → α} {s : α} {inv : α → Prop}
    (init : inv s) (step : ∀ n y, inv y → inv (f n y)) (n : Nat) :
    inv (natFold s f n) := by
  induction n with
  | zero => exact init
  | succ n ih => exact step n _ ih

def findStep (key : α → Nat) (t : Nat) (s : Option α) (x : α) :=
  if Nat.beq (key x) t then some x else s

theorem find_present {key : α → Nat} {t : Nat} (h : t ∈ xs.map key) :
    ∃ x, xs.foldl (findStep key t) none = some x := by
  have go : ∀ (zs : List α) (s : Option α), t ∈ zs.map key ∨ s ≠ none →
      ∃ x, zs.foldl (findStep key t) s = some x := by
    intro zs
    induction zs with
    | nil =>
      intro s ready
      cases ready with
      | inl empty => cases empty
      | inr nonempty =>
        cases s with
        | none => exact False.elim (nonempty rfl)
        | some x => exact ⟨x, rfl⟩
    | cons x ys ih =>
      intro s ready
      rw [List.foldl, findStep]
      cases eq : Nat.beq (key x) t with
      | true => exact ih _ (.inr (fun bad => by cases bad))
      | false =>
        apply ih
        cases ready with
        | inr nonempty => exact .inr nonempty
        | inl here =>
          cases here with
          | head => rw [nat_beq_refl] at eq; cases eq
          | tail _ mem => exact .inl mem
  exact go _ _ (.inl h)

theorem find_sound {key : α → Nat} {t : Nat} {x : α}
    (h : xs.foldl (findStep key t) none = some x) : x ∈ xs ∧ key x = t := by
  let inv := fun s : Option α => ∀ z, s = some z → z ∈ xs ∧ key z = t
  have found : inv (xs.foldl (findStep key t) none) := by
    refine Every.fold (P := fun z => z ∈ xs) (fun _ h => h) (fun _ bad => by cases bad) ?_
    intro s z hs mem
    unfold findStep
    cases test : Nat.beq (key z) t with
    | false => exact hs
    | true =>
      intro y hy
      have same : z = y := Option.some.inj hy
      subst y
      exact ⟨mem, Nat.eq_of_beq_eq_true test⟩
  exact found x h

theorem tag_member {key : α → Nat} {x : α} (h : x ∈ xs) : key x ∈ xs.map key := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

end Lists

abbrev Tree := List MiriTopoNode

def Known (tree : Tree) (t : Nat) : Prop := t ∈ tree.map MiriTopoNode.tag

inductive Topology (r : Nat) : Tree → Prop where
  | root : Topology r [⟨r, none, []⟩]
  | child {tree parent tag} (h : Topology r tree) (p : Known tree parent)
      (fresh : ¬Known tree tag) : Topology r (miriInsertChildTopo tree parent tag)

variable {r parent t c : Nat} {tree : Tree}

theorem Known.found (h : Known tree t) : ∃ n, miriFindTopoNode? t tree = some n :=
  find_present h

theorem missing (h : ¬Known tree t) : miriFindTopoNode? t tree = none := by
  cases found : miriFindTopoNode? t tree with
  | none => rfl
  | some n =>
    have info := find_sound (key := MiriTopoNode.tag) (t := t) (xs := tree) found
    apply False.elim
    apply h
    rw [← info.2]
    exact tag_member info.1

private def attach (parent c : Nat) (n : MiriTopoNode) : MiriTopoNode :=
  if Nat.beq n.tag parent then ⟨n.tag, n.parent, n.children ++ [c]⟩ else n

theorem insert_domain (tree : Tree) (p c : Nat) :
    (miriInsertChildTopo tree p c).map MiriTopoNode.tag =
      tree.map MiriTopoNode.tag ++ [c] := by
  unfold miriInsertChildTopo
  rw [map_append]
  have keep : (tree.map (attach p c)).map MiriTopoNode.tag = tree.map MiriTopoNode.tag := by
    induction tree with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, ih]
      unfold attach
      cases Nat.beq x.tag p <;> rfl
  exact congrArg (fun tags => tags ++ [c]) keep

theorem Known.old (h : Known tree t) (parent c : Nat) :
    Known (miriInsertChildTopo tree parent c) t := by
  unfold Known
  rw [insert_domain]
  exact List.mem_append_left _ h

theorem new_known (tree : Tree) (parent c : Nat) :
    Known (miriInsertChildTopo tree parent c) c := by
  unfold Known
  rw [insert_domain]
  exact List.mem_append_right _ (.head _)

theorem Topology.known (h : Topology r tree) : Known tree r := by
  induction h with
  | root => exact .head _
  | child _ _ _ ih => exact ih.old _ _

private def rootStep (k : Nat) (n : MiriTopoNode) : Nat :=
  match n.parent with
  | none => k + 1
  | some _ => k

theorem Topology.single (h : Topology r tree) : miriTreeHasMultipleRoots tree = false := by
  have nodes : tree.foldl rootStep 0 = 1 := by
    induction h with
    | root => rfl
    | @child tr p c _ _ _ ih =>
      have mapped : ∀ xs : Tree, ∀ k,
          (xs.map (attach p c)).foldl rootStep k = xs.foldl rootStep k := by
        intro xs
        induction xs with
        | nil => intro k; rfl
        | cons x xs rest =>
          intro k
          rw [List.map_cons, List.foldl, rest]
          unfold attach
          cases Nat.beq x.tag p <;> rfl
      change ((tr.map (attach p c)) ++ [MiriTopoNode.mk c (some p) []]).foldl rootStep 0 = 1
      rw [fold_append, mapped, ih]
      rfl
  change Nat.blt 1 (tree.foldl rootStep 0) = false
  rw [nodes]
  rfl

private def Child (r : Nat) (tree : Tree) (c : Nat) := Known tree c ∧ c ≠ r

private def Linked (r : Nat) (tree : Tree) (n : MiriTopoNode) : Prop :=
  (∀ t, n.parent = some t → Known tree t) ∧ Every (Child r tree) n.children

private theorem links (h : Topology r tree) : Every (Linked r tree) tree := by
  induction h with
  | root => exact .cons ⟨(fun _ eq => by cases eq), .nil⟩ .nil
  | @child tr p c prev registered fresh ih =>
    have desc : Child r (miriInsertChildTopo tr p c) c :=
      ⟨new_known _ _ _, fun eq => fresh (eq.symm ▸ prev.known)⟩
    change Every _ ((tr.map (attach p c)) ++ [MiriTopoNode.mk c (some p) []])
    refine Every.append (ih.map ?_) (.cons ?_ .nil)
    · intro x hx
      have old : Every (Child r (miriInsertChildTopo tr p c)) x.children := by
        intro z mem
        let ⟨ok, child⟩ := hx.2 z mem
        exact ⟨ok.old _ _, child⟩
      unfold attach
      cases Nat.beq x.tag p with
      | false => exact ⟨fun z hz => (hx.1 z hz).old _ _, old⟩
      | true => exact ⟨fun z hz => (hx.1 z hz).old _ _, old.append (.cons desc .nil)⟩
    · refine ⟨?_, .nil⟩
      intro z hz
      have same : p = z := Option.some.inj hz
      subst z
      exact registered.old _ _

private theorem found_links (h : Topology r tree) {n : MiriTopoNode}
    (found : miriFindTopoNode? t tree = some n) : Linked r tree n :=
  links h _ (find_sound (key := MiriTopoNode.tag) (t := t) (xs := tree) found).1

private theorem children (h : Topology r tree) (t : Nat) :
    Every (Child r tree) (miriChildrenOfTag t tree) := by
  unfold miriChildrenOfTag
  cases found : miriFindTopoNode? t tree with
  | none => exact .nil
  | some n => exact (found_links h found).2

private theorem ancestors (h : Topology r tree) (ok : Known tree t) :
    Every (Known tree) (miriAncestorPath tree t) := by
  let step := fun (_ : Nat) (acc : List Nat × Option Nat) =>
    match acc.2 with
    | none => acc
    | some cur =>
      match miriFindTopoNode? cur tree with
      | none => (cur :: acc.1, none)
      | some n => (cur :: acc.1, n.parent)
  let inv := fun s : List Nat × Option Nat =>
    Every (Known tree) s.1 ∧ ∀ z, s.2 = some z → Known tree z
  have valid : inv (natFold ([], some t) step tree.length) := by
    refine iterate (inv := inv) ⟨.nil, ?_⟩ ?_ _
    · intro z eq
      have same : t = z := Option.some.inj eq
      subst z
      exact ok
    · intro k a prev
      unfold step
      cases b : a.2 with
      | none => exact prev
      | some cur =>
        have parent := prev.2 cur b
        let ⟨n, found⟩ := parent.found
        dsimp only
        rw [found]
        exact ⟨.cons parent prev.1, (found_links h found).1⟩
  let pair := natFold ([], some t) step tree.length
  have final : Every (Known tree) (match pair.2 with
      | none => pair.1
      | some z => z :: pair.1) := by
    cases eq : pair.2 with
    | none => exact valid.1
    | some z => exact .cons (valid.2 z eq) valid.1
  exact final.reverse

private theorem filter {xs : List Nat} (ok : Every (Child r tree) xs) (avoid : Option Nat) :
    Every (Child r tree) (filterOutOpt avoid xs) := by
  unfold filterOutOpt
  refine ok.fold (inv := Every (Child r tree)) .nil ?_
  intro acc x prev child
  have more := prev.append (.cons child .nil)
  cases avoid with
  | none => exact more
  | some z =>
    dsimp only
    cases Nat.beq x z with
    | true => exact prev
    | false => exact more

private theorem roots (h : Topology r tree) (path : List Nat) (mode : MiriVisitMode) :
    Every (Child r tree) (miriInitialForeignRoots tree path mode) := by
  unfold miriInitialForeignRoots
  refine fold_inv (inv := fun a : List Nat × Option Nat × Bool =>
    Every (Child r tree) a.1) .nil ?_
  intro acc x prev
  dsimp only
  apply Every.append prev
  cases ((!acc.2.2) || miriIsVisitChildren mode) with
  | true => exact filter (children h x).reverse _
  | false => exact .nil

/-- The root can only be accessed locally. This property holds for all
traversal events, including those pruned by SIFA on a later read. -/
def Allowed (r : Nat) (tree : Tree) (ev : MiriTraversalEvent) : Prop :=
  Known tree ev.tag ∧ (ev.rel = .foreignAccess → ev.tag ≠ r)

private theorem foreign (h : Topology r tree) (skip : List Nat) (child : Child r tree t) :
    Every (Allowed r tree) (miriForeignPostorder tree skip t) := by
  let inv := fun (visit : Nat → List MiriTraversalEvent) =>
    ∀ j, Child r tree j → Every (Allowed r tree) (visit j)
  unfold miriForeignPostorder
  refine iterate (inv := inv) (fun _ _ => .nil) ?_ _ t child
  intro _ visit prev x hx
  dsimp only
  cases miriNatListMem x skip with
  | true => exact .nil
  | false =>
    refine Every.append ?_ (.cons ⟨hx.1, fun _ => hx.2⟩ .nil)
    refine (children h x).reverse.fold (inv := Every (Allowed r tree)) .nil ?_
    intro acc y before item
    exact before.append (prev y item)

theorem traversal (h : Topology r tree) (ok : Known tree t) (seg : MiriSegment)
    (kind : MiriAccessKind) (mode : MiriVisitMode) :
    Every (Allowed r tree) (miriTraverseSegmentEvents tree seg t kind mode) := by
  unfold miriTraverseSegmentEvents
  refine Every.append ((ancestors h ok).map ?_) ?_
  · intro x member
    exact ⟨member, fun bad => by cases bad⟩
  · refine (roots h _ _).fold (inv := Every (Allowed r tree)) .nil ?_
    intro acc y prev child
    exact prev.append (foreign h _ child)

theorem Topology.kids (h : Topology r tree) (t : Nat) :
    Every (fun x => Known tree x ∧ x ≠ r) (miriChildrenOfTag t tree) := children h t

end Anneal.MirWp.ReadTree
