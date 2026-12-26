-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterTree
import SharedNodes
import Init.Data.List.Lemmas

namespace WriterEvents
open Trusted.MirSemantics WriterTree

private theorem childSource {tree : List MiriTopoNode} {t c : Nat}
    (h : c ∈ (miriChildrenOfTag t tree).reverse) :
    ∃ n, n ∈ tree ∧ n.tag = t ∧ c ∈ n.children := by
  have mem := List.mem_reverse.mp h
  unfold miriChildrenOfTag at mem
  cases hit : miriFindTopoNode? t tree with
  | none => rw [hit] at mem; cases mem
  | some n =>
    rw [hit] at mem
    let ⟨hn, tag⟩ := SharedNodes.found hit
    exact ⟨n, hn, tag, mem⟩

private theorem filterSource {skip : Option Nat} {xs : List Nat} {c : Nat} :
    c ∈ filterOutOpt skip xs → c ∈ xs ∧ skip ≠ some c := by
  unfold filterOutOpt
  refine List.foldlRecOn (motive := fun acc : List Nat =>
    c ∈ acc → c ∈ xs ∧ skip ≠ some c) xs _ ?_ ?_
  · intro h
    cases h
  intro acc ih x hx
  have keep (ne : skip ≠ some x) : c ∈ acc ++ [x] → c ∈ xs ∧ skip ≠ some c := by
    intro h
    cases List.mem_append.mp h with
    | inl old => exact ih old
    | inr last => rw [List.mem_singleton.mp last]; exact ⟨hx, ne⟩
  cases skip with
  | none => exact keep (fun eq => nomatch eq)
  | some s =>
    dsimp only
    cases eq : Nat.beq x s with
    | true => exact ih
    | false =>
      apply keep
      intro same
      cases same
      rw [Nat.beq_refl] at eq
      cases eq

-- The ancestor fold stores the path in reverse. Its head is the previous
-- tag, which the traversal filters out of the next list of children.
private theorem rootsStep (tree : List MiriTopoNode) (mode : MiriVisitMode)
    (rev : List Nat) (t : Nat) :
    miriInitialForeignRoots tree (t :: rev).reverse mode =
      miriInitialForeignRoots tree rev.reverse mode ++
        (if !rev.isEmpty || miriIsVisitChildren mode then
          filterOutOpt rev.head? (miriChildrenOfTag t tree).reverse
        else []) := by
  unfold miriInitialForeignRoots
  rw [List.reverse_cons, SharedNodes.foldLast]
  cases rev with
  | nil => rfl
  | cons x xs => rw [List.reverse_cons, SharedNodes.foldLast]; rfl

private def ValidPath (p : Path) (tree : List MiriTopoNode)
    (mode : MiriVisitMode) (path : List Nat) : Prop :=
  (∀ t, t ∈ path → p.live t) ∧
    ∀ c, c ∈ miriInitialForeignRoots tree path mode → p.seen c ∧ ¬ p.writer c

private theorem extend {p : Path} {tree : List MiriTopoNode}
    {mode : MiriVisitMode} {rev : List Nat} {t : Nat} (shape : Shape p tree)
    (ok : ValidPath p tree mode rev.reverse) (live : p.live t)
    (only : (!rev.isEmpty || miriIsVisitChildren mode) = true →
      ∀ n, n ∈ tree → n.tag = t → ∀ c, c ∈ n.children → p.writer c →
        rev.head? = some c) : ValidPath p tree mode (t :: rev).reverse := by
  constructor
  · intro x hx
    cases List.mem_cons.mp (List.mem_reverse.mp hx) with
    | inl eq => cases eq; exact live
    | inr old => exact ok.1 x (List.mem_reverse.mpr old)
  intro c hc
  rw [rootsStep] at hc
  cases List.mem_append.mp hc with
  | inl old => exact ok.2 c old
  | inr new =>
    cases visit : (!rev.isEmpty || miriIsVisitChildren mode) with
    | false => rw [visit] at new; cases new
    | true =>
      rw [visit] at new
      let ⟨child, kept⟩ := filterSource new
      let ⟨n, hn, tag, mem⟩ := childSource child
      exact ⟨(shape.nodes.sound n hn).2.2 c mem,
        fun writer => kept (only visit n hn tag c mem writer)⟩

-- The tip is the last writer. A reader cannot be a writer's parent.
private theorem extendActive {p : Path} {tree : List MiriTopoNode}
    {mode : MiriVisitMode} {rev : List Nat} {t : Nat} (shape : Shape p tree)
    (ok : ValidPath p tree mode rev.reverse) (active : p.active t) :
    ValidPath p tree mode (t :: rev).reverse := by
  apply extend shape ok
  · cases active with
    | inl tip => rw [tip]; exact .inl shape.tip
    | inr reader => exact .inr reader
  intro _ n hn tag c hc writer
  have child := shape.child n hn c hc writer
  rw [tag] at child
  cases active with
  | inl tip =>
    rw [tip] at child
    exact False.elim (Nat.not_lt_of_ge (shape.last c writer) child.2)
  | inr reader => exact False.elim (shape.separate t child.1 reader)

private theorem ancestors {p : Path} {tree : List MiriTopoNode}
    {t : Nat} {k : MiriAccessKind} {mode : MiriVisitMode}
    (shape : Shape p tree) (access : Access p t k mode) :
    ValidPath p tree mode (miriAncestorPath tree t) := by
  -- The traversal includes the pending tag even at fuel exhaustion.
  let full (s : List Nat × Option Nat) :=
    match s.2 with
    | none => s.1
    | some cur => cur :: s.1
  unfold miriAncestorPath
  apply SharedNodes.natFoldPreserves (fun s =>
    ValidPath p tree mode (full s).reverse)
  · have empty : ValidPath p tree mode [].reverse := by
      constructor <;> intro x hx <;> cases hx
    cases access.start with
    | inl active => exact extendActive shape empty active
    | inr skip =>
      apply extend shape empty (.inl skip.2)
      rw [skip.1]
      intro h
      cases h
  intro _ s ih
  cases s with
  | mk rev next =>
    cases next with
    | none => exact ih
    | some cur =>
      change ValidPath p tree mode (cur :: rev).reverse at ih
      have live := ih.1 cur (List.mem_reverse.mpr (.head _))
      let ⟨n, hit⟩ := shape.nodes.complete cur (shape.known cur live)
      let ⟨hn, tag⟩ := SharedNodes.found hit
      -- Rewrite before unfolding `full` to avoid function extensionality
      -- inside the branches of the match on the pending parent.
      dsimp only
      rw [hit]
      dsimp only [full]
      cases par : n.parent with
      | none => exact ih
      | some a =>
        have parent := shape.parent n hn a par
        rw [← tag] at live
        cases live with
        | inr reader => exact extendActive shape ih (parent.1 reader)
        | inl writer =>
          -- The parent's only possible writer child is the tag we skip.
          let ⟨wa, _, only⟩ := parent.2 writer
          apply extend shape ih (.inl wa)
          intro _ m hm eq c hc wc
          rw [only m hm eq c hc wc, tag]
          rfl

private theorem walkSource {roots : List Nat}
    {walk : Nat → List MiriTraversalEvent} {ev : MiriTraversalEvent} :
    ev ∈ roots.foldl (fun acc t => acc ++ walk t) [] →
      ∃ t, t ∈ roots ∧ ev ∈ walk t := by
  refine List.foldlRecOn (motive := fun acc : List MiriTraversalEvent =>
    ev ∈ acc → ∃ t, t ∈ roots ∧ ev ∈ walk t) roots _ ?_ ?_
  · intro h
    cases h
  intro acc ih t ht h
  cases List.mem_append.mp h with
  | inl old => exact ih old
  | inr new => exact ⟨t, ht, new⟩

-- A writer child would require a writer parent. Thus any subtree rooted
-- off the spine stays off it, regardless of which tags the segment skips.
private theorem postorder {p : Path} {tree : List MiriTopoNode}
    (shape : Shape p tree) (k : MiriAccessKind) (skip : List Nat) :
    ∀ t, p.seen t ∧ ¬ p.writer t → ∀ ev,
      ev ∈ miriForeignPostorder tree skip t → Allowed p k ev := by
  unfold miriForeignPostorder
  apply SharedNodes.natFoldPreserves
    (fun walk : Nat → List MiriTraversalEvent =>
      ∀ t, p.seen t ∧ ¬ p.writer t → ∀ ev, ev ∈ walk t → Allowed p k ev)
  · intro t ht ev h
    cases h
  intro _ walk ih t ht ev
  cases miriNatListMem t skip with
  | true => intro h; cases h
  | false =>
    intro h
    cases List.mem_append.mp h with
    | inl children =>
      let ⟨c, hc, he⟩ := walkSource children
      let ⟨n, hn, tag, mem⟩ := childSource hc
      refine ih c ⟨(shape.nodes.sound n hn).2.2 c mem, ?_⟩ ev he
      intro writer
      exact ht.2 (tag ▸ (shape.child n hn c mem writer).1)
    | inr last =>
      rw [List.mem_singleton.mp last]
      exact ⟨ht.1, (fun eq => nomatch eq), fun _ => ht.2⟩

theorem eventLaw : WriterTree.EventLaw := by
  intro p tree shape t k mode access seg ev h
  have path := ancestors shape access
  unfold miriTraverseSegmentEvents at h
  cases List.mem_append.mp h with
  | inl here =>
    let ⟨x, hx, eq⟩ := SharedNodes.mapSource here
    rw [← eq]
    have live := path.1 x hx
    refine ⟨shape.known x live, fun _ => ⟨live, ?_⟩, fun e => nomatch e⟩
    intro write
    cases live with
    | inl writer => exact writer
    | inr reader => exact False.elim ((access.write write).2 x reader)
  | inr other =>
    let ⟨r, hr, he⟩ := walkSource other
    exact postorder shape k _ r (path.2 r hr) ev he

end WriterEvents
