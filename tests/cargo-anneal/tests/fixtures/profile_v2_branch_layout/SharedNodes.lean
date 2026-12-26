-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedTree
import Init.Data.List.Lemmas

namespace SharedNodes
open SharedTree Trusted.MirSemantics

-- Use list induction for map membership and appending a final element.
-- The corresponding library lemmas would require quotient soundness.
private theorem mapSource {α β : Type} {xs : List α} {f : α → β} {b : β}
    (h : b ∈ xs.map f) : ∃ a, a ∈ xs ∧ f a = b := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    cases List.mem_cons.mp h with
    | inl eq => exact ⟨a, .head _, eq.symm⟩
    | inr rest =>
      let ⟨x, hx, eq⟩ := ih rest
      exact ⟨x, .tail _ hx, eq⟩

private theorem foldLast {α β : Type} {f : β → α → β}
    {xs : List α} {x : α} {init : β} :
    (xs ++ [x]).foldl f init = f (xs.foldl f init) x := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem found {tree : List MiriTopoNode} {tag : Nat}
    {n : MiriTopoNode} :
    miriFindTopoNode? tag tree = some n → n ∈ tree ∧ n.tag = tag := by
  unfold miriFindTopoNode?
  refine List.foldlRecOn (motive := fun result =>
    result = some n → n ∈ tree ∧ n.tag = tag) tree _ ?_ ?_
  · intro h
    cases h
  · intro acc ih x hx
    cases eq : Nat.beq x.tag tag with
    | false => exact ih
    | true =>
      intro h
      cases h
      exact ⟨hx, Nat.eq_of_beq_eq_true eq⟩

private theorem natFoldPreserves {α : Type} (P : α → Prop)
    {init : α} {step : Nat → α → α} {fuel : Nat} (start : P init)
    (next : ∀ i acc, P acc → P (step i acc)) : P (natFold init step fuel) := by
  induction fuel with
  | zero => exact start
  | succ i ih => exact next i _ ih

private theorem ancestors {known : Tags} {tree : List MiriTopoNode}
    (nodes : Nodes known tree) {t : Nat} (ht : known t) :
    ∀ x, x ∈ miriAncestorPath tree t → known x := by
  -- At fuel exhaustion the pending parent also appears in the path.
  let valid (s : List Nat × Option Nat) :=
    (∀ x, x ∈ s.1 → known x) ∧ (∀ x, s.2 = some x → known x)
  have finish {s : List Nat × Option Nat} (ok : valid s) :
      ∀ x, x ∈ (match s.2 with
        | none => s.1
        | some p => p :: s.1).reverse → known x := by
    intro x hx
    have mem := List.mem_reverse.mp hx
    cases h : s.2 with
    | none =>
      rw [h] at mem
      exact ok.1 x mem
    | some p =>
      rw [h] at mem
      cases List.mem_cons.mp mem with
      | inl eq => cases eq; exact ok.2 _ h
      | inr rest => exact ok.1 _ rest
  unfold miriAncestorPath
  apply finish
  apply natFoldPreserves valid
  · constructor
    · intro x hx
      cases hx
    · intro x hx
      cases hx
      exact ht
  · intro _ s ok
    cases hc : s.2 with
    | none => exact ok
    | some cur =>
      have hcur := ok.2 cur hc
      let ⟨n, hit⟩ := nodes.complete cur hcur
      dsimp only
      rw [hit]
      refine ⟨?_, (nodes.sound n (found hit).1).2.1⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl eq => cases eq; exact hcur
      | inr rest => exact ok.1 _ rest

private theorem children {known : Tags} {tree : List MiriTopoNode}
    (nodes : Nodes known tree) (t : Nat) :
    ∀ x, x ∈ (miriChildrenOfTag t tree).reverse → known x := by
  unfold miriChildrenOfTag
  cases hit : miriFindTopoNode? t tree with
  | none => intro x hx; cases hx
  | some n =>
    intro x hx
    exact (nodes.sound n (found hit).1).2.2 x (List.mem_reverse.mp hx)

private theorem filtered {known : Tags} {xs : List Nat}
    (ok : ∀ x, x ∈ xs → known x) (skip : Option Nat) :
    ∀ x, x ∈ filterOutOpt skip xs → known x := by
  intro x
  unfold filterOutOpt
  refine List.foldlRecOn (motive := fun acc : List Nat => x ∈ acc → known x)
    xs _ ?_ ?_
  · intro hx
    cases hx
  · intro acc ih y hy
    have keep : x ∈ acc ++ [y] → known x := by
      intro hx
      cases List.mem_append.mp hx with
      | inl old => exact ih old
      | inr last => rw [List.mem_singleton.mp last]; exact ok _ hy
    cases skip with
    | none => exact keep
    | some s =>
      dsimp only
      cases Nat.beq y s with
      | true => exact ih
      | false => exact keep

private theorem foreignRoots {known : Tags} {tree : List MiriTopoNode}
    (nodes : Nodes known tree) (path : List Nat) (mode : MiriVisitMode) :
    ∀ x, x ∈ miriInitialForeignRoots tree path mode → known x := by
  intro x
  unfold miriInitialForeignRoots
  refine List.foldlRecOn (motive := fun s : List Nat × Option Nat × Bool =>
    x ∈ s.1 → known x) path _ ?_ ?_
  · intro hx
    cases hx
  · intro s ih cur _ hx
    dsimp only at hx
    cases List.mem_append.mp hx with
    | inl old => exact ih old
    | inr siblings =>
      cases visit : (!s.2.2 || miriIsVisitChildren mode) with
      | false => rw [visit] at siblings; cases siblings
      | true =>
        rw [visit] at siblings
        exact filtered (children nodes cur) s.2.1 x siblings

private theorem collect {known : Tags} {roots : List Nat}
    {walk : Nat → List MiriTraversalEvent} (ok : ∀ t, t ∈ roots → known t)
    (each : ∀ t, known t → ∀ ev, ev ∈ walk t → known ev.tag) :
    ∀ ev, ev ∈ roots.foldl (fun acc t => acc ++ walk t) [] → known ev.tag := by
  intro ev
  refine List.foldlRecOn (motive := fun acc : List MiriTraversalEvent =>
    ev ∈ acc → known ev.tag) roots _ ?_ ?_
  · intro h
    cases h
  · intro acc ih t ht h
    cases List.mem_append.mp h with
    | inl old => exact ih old
    | inr new => exact each t (ok t ht) ev new

-- Segment entries can prune foreign subtrees. Closure under child links
-- suffices for every skip list and every depth bound.
private theorem postorder {known : Tags} {tree : List MiriTopoNode}
    (nodes : Nodes known tree) (skip : List Nat) :
    ∀ t, known t → ∀ ev, ev ∈ miriForeignPostorder tree skip t →
      known ev.tag := by
  unfold miriForeignPostorder
  apply natFoldPreserves (fun walk : Nat → List MiriTraversalEvent =>
    ∀ t, known t → ∀ ev, ev ∈ walk t → known ev.tag)
  · intro t ht ev h
    cases h
  · intro _ walk ih t ht
    cases miriNatListMem t skip with
    | true => intro ev h; cases h
    | false =>
      intro ev h
      cases List.mem_append.mp h with
      | inl child => exact collect (children nodes t) ih ev child
      | inr last => rw [List.mem_singleton.mp last]; exact ht

theorem eventLaw : EventLaw := by
  intro known tree nodes t ht seg mode ev h
  unfold miriTraverseSegmentEvents at h
  cases List.mem_append.mp h with
  | inl here =>
    let ⟨x, hx, eq⟩ := mapSource here
    rw [← eq]
    exact ancestors nodes ht x hx
  | inr other =>
    exact collect (foreignRoots nodes _ mode) (postorder nodes _) ev other

-- Tags may repeat. A tag-preserving map leaves the last match in place.
-- Only an appended child with the requested tag can replace that match.
private theorem findAfterInsert {tree : List MiriTopoNode} {t : Nat}
    {update : MiriTopoNode → MiriTopoNode} {child : MiriTopoNode}
    (tags : ∀ x, (update x).tag = x.tag) :
    miriFindTopoNode? t (tree.map update ++ [child]) =
      if Nat.beq child.tag t then some child
      else (miriFindTopoNode? t tree).map update := by
  unfold miriFindTopoNode?
  rw [foldLast, List.foldl_map]
  cases Nat.beq child.tag t with
  | true => rfl
  | false =>
    refine List.foldl_hom (Option.map update) (init := none) ?_
    intro acc x
    rw [tags]
    cases Nat.beq x.tag t <;> rfl

theorem insertLaw : InsertLaw := by
  intro known tree nodes p n hp fresh
  constructor
  · cases hit : miriFindTopoNode? n tree with
    | none => rfl
    | some x =>
      let ⟨hx, eq⟩ := found hit
      exact False.elim (fresh (eq ▸ (nodes.sound x hx).1))
  let update (x : MiriTopoNode) :=
    if Nat.beq x.tag p then { x with children := x.children ++ [n] } else x
  let child : MiriTopoNode := ⟨n, some p, []⟩
  have tags (x : MiriTopoNode) : (update x).tag = x.tag := by
    unfold update
    cases Nat.beq x.tag p <;> rfl
  have parents (x : MiriTopoNode) : (update x).parent = x.parent := by
    unfold update
    cases Nat.beq x.tag p <;> rfl
  change Nodes (add known n) (tree.map update ++ [child])
  constructor
  · refine Eq.trans ?_ nodes.roots
    unfold miriTreeHasMultipleRoots
    apply congrArg (Nat.blt 1)
    rw [foldLast, List.foldl_map]
    refine List.foldl_hom id (init := 0) ?_
    intro acc x
    dsimp only [id]
    rw [parents]
  · intro t ht
    rw [findAfterInsert tags]
    cases ht with
    | inl old =>
      let ⟨x, hit⟩ := nodes.complete t old
      rw [hit]
      cases Nat.beq child.tag t <;> exact ⟨_, rfl⟩
    | inr eq =>
      subst t
      rw [ite_eq_left (Nat.beq_refl n)]
      exact ⟨child, rfl⟩
  · intro x hx
    cases List.mem_append.mp hx with
    | inl mapped =>
      let ⟨y, hy, eq⟩ := mapSource mapped
      rw [← eq, tags, parents]
      let ⟨tag, parent, kids⟩ := nodes.sound y hy
      refine ⟨.inl tag, fun a ha => .inl (parent a ha), ?_⟩
      intro c hc
      unfold update at hc
      cases b : Nat.beq y.tag p with
      | false =>
        rw [b] at hc
        exact .inl (kids c hc)
      | true =>
        rw [b] at hc
        cases List.mem_append.mp hc with
        | inl old => exact .inl (kids c old)
        | inr last => exact .inr (List.mem_singleton.mp last)
    | inr last =>
      rw [List.mem_singleton.mp last]
      refine ⟨.inr rfl, ?_, ?_⟩
      · intro a ha
        cases ha
        exact .inl hp
      · intro c hc
        cases hc

end SharedNodes
