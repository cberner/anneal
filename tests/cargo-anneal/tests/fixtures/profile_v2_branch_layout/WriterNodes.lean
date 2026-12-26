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

namespace WriterNodes
open WriterTree Trusted.MirSemantics

-- Insertion updates every node with the parent tag. Tags may repeat, so
-- recover the original node from list membership instead of a tag lookup.
private theorem source {tree : List MiriTopoNode} {a n : Nat} {x : MiriTopoNode}
    (hx : x ∈ miriInsertChildTopo tree a n) :
    (∃ y, y ∈ tree ∧ x.tag = y.tag ∧ x.parent = y.parent ∧
      ∀ c, c ∈ x.children → c ∈ y.children ∨ (x.tag = a ∧ c = n)) ∨
    x = ⟨n, some a, []⟩ := by
  induction tree with
  | nil => exact .inr (List.mem_singleton.mp hx)
  | cons y ys ih =>
    cases List.mem_cons.mp hx with
    | inl first =>
      subst x
      left
      refine ⟨y, .head _, ?_⟩
      dsimp only
      cases b : Nat.beq y.tag a with
      | false => exact ⟨rfl, rfl, fun _ hc => .inl hc⟩
      | true =>
        refine ⟨rfl, rfl, ?_⟩
        intro c hc
        cases List.mem_append.mp hc with
        | inl old => exact .inl old
        | inr last =>
          exact .inr ⟨Nat.eq_of_beq_eq_true b, List.mem_singleton.mp last⟩
    | inr rest =>
      cases ih rest with
      | inl old =>
        let ⟨z, hz, same⟩ := old
        exact .inl ⟨z, .tail _ hz, same⟩
      | inr new => exact .inr new

private theorem childSource {tree : List MiriTopoNode} {a n c : Nat}
    {x : MiriTopoNode} (hx : x ∈ miriInsertChildTopo tree a n)
    (hc : c ∈ x.children) :
    (∃ y, y ∈ tree ∧ x.tag = y.tag ∧ c ∈ y.children) ∨ (x.tag = a ∧ c = n) := by
  cases source hx with
  | inl old =>
    let ⟨y, hy, tag, _, kids⟩ := old
    cases kids c hc with
    | inl prev => exact .inl ⟨y, hy, tag, prev⟩
    | inr new => exact .inr new
  | inr new =>
    subst x
    cases hc

private theorem share {p : Path} {tree : List MiriTopoNode} {a n : Nat}
    (s : Shape p tree) (ha : p.active a) (fresh : ¬ p.seen n)
    (nodes : SharedTree.Nodes (p.share n).seen (miriInsertChildTopo tree a n)) :
    Shape (p.share n) (miriInsertChildTopo tree a n) := by
  have notWriter : ¬ p.writer n := fun w => fresh (s.known n (.inl w))
  have keepActive {t} (h : p.active t) : (p.share n).active t :=
    h.elim (fun eq => .inl eq) (fun r => .inr (.inl r))
  have oldWriterEdge {x c} (hx : x ∈ miriInsertChildTopo tree a n)
      (hc : c ∈ x.children) (w : p.writer c) :
      ∃ y, y ∈ tree ∧ x.tag = y.tag ∧ c ∈ y.children := by
    cases childSource hx hc with
    | inl old => exact old
    | inr new => exact False.elim (notWriter (new.2 ▸ w))
  refine ⟨nodes, s.tip, ?_, ?_, s.last, ?_, ?_⟩
  · intro t w r
    cases r with
    | inl old => exact s.separate t w old
    | inr eq => exact notWriter (eq ▸ w)
  · intro t live
    cases live with
    | inl w => exact .inl (s.known t (.inl w))
    | inr r =>
      cases r with
      | inl old => exact .inl (s.known t (.inr old))
      | inr eq => exact .inr eq
  · intro x hx b hb
    cases source hx with
    | inl old =>
      let ⟨y, hy, tag, par, _⟩ := old
      rw [tag]
      have prev := s.parent y hy b (par.symm.trans hb)
      constructor
      · intro r
        cases r with
        | inl old => exact keepActive (prev.1 old)
        | inr eq => exact False.elim (fresh (eq ▸ (s.nodes.sound y hy).1))
      · intro w
        let ⟨wb, lt, only⟩ := prev.2 w
        refine ⟨wb, lt, ?_⟩
        intro m hm eq c hc wc
        let ⟨z, hz, tag, child⟩ := oldWriterEdge hm hc wc
        exact only z hz (tag.symm.trans eq) c child wc
    | inr new =>
      subst x
      cases hb
      exact ⟨fun _ => keepActive ha, fun w => False.elim (notWriter w)⟩
  · intro x hx c hc wc
    let ⟨y, hy, tag, child⟩ := oldWriterEdge hx hc wc
    rw [tag]
    exact s.child y hy c child wc

-- A push and a share insert the same node. Reuse the shared shape for
-- edges between old writers. The tip cannot have an old writer child
-- because writer tags increase strictly and the tip was last.
private theorem push {p : Path} {tree : List MiriTopoNode} {n : Nat}
    (s : Shape p tree) (fresh : ¬ p.seen n) (lt : p.tip < n)
    (h : Shape (p.share n) (miriInsertChildTopo tree p.tip n)) :
    Shape (p.push n) (miriInsertChildTopo tree p.tip n) := by
  have atTip {x} (hx : x ∈ miriInsertChildTopo tree p.tip n)
      (hc : n ∈ x.children) : x.tag = p.tip := by
    cases childSource hx hc with
    | inl old =>
      let ⟨y, hy, _, child⟩ := old
      exact False.elim (fresh ((s.nodes.sound y hy).2.2 n child))
    | inr new => exact new.1
  refine ⟨h.nodes, .inr rfl, fun _ _ r => r, ?_, ?_, ?_, ?_⟩
  · intro t live
    cases live with
    | inl w =>
      cases w with
      | inl old => exact .inl (s.known t (.inl old))
      | inr eq => exact .inr eq
    | inr r => cases r
  · intro t w
    cases w with
    | inl old => exact Nat.le_trans (s.last t old) (Nat.le_of_lt lt)
    | inr eq => exact Nat.le_of_eq eq
  · intro x hx a ha
    refine ⟨fun r => False.elim r, ?_⟩
    intro w
    cases w with
    | inl old =>
      let ⟨wa, before, only⟩ := (h.parent x hx a ha).2 old
      refine ⟨.inl wa, before, ?_⟩
      intro m hm eq c hc wc
      cases wc with
      | inl prev => exact only m hm eq c hc prev
      | inr new =>
        subst c
        have earlier := Nat.lt_of_lt_of_le before (s.last _ old)
        exact False.elim (Nat.ne_of_lt earlier (eq.symm.trans (atTip hm hc)))
    | inr new =>
      cases source hx with
      | inl old =>
        let ⟨y, hy, tag, _⟩ := old
        exact False.elim (fresh ((tag.symm.trans new) ▸ (s.nodes.sound y hy).1))
      | inr child =>
        subst x
        cases ha
        refine ⟨.inl s.tip, lt, ?_⟩
        intro m hm eq c hc wc
        cases wc with
        | inr same => exact same
        | inl prev =>
          have later := (h.child m hm c hc prev).2
          rw [eq] at later
          exact False.elim (Nat.not_lt_of_ge (s.last c prev) later)
  · intro x hx c hc wc
    cases wc with
    | inl prev =>
      let ⟨w, before⟩ := h.child x hx c hc prev
      exact ⟨.inl w, before⟩
    | inr new =>
      subst c
      rw [atTip hx hc]
      exact ⟨.inl s.tip, lt⟩

theorem insertLaw : WriterTree.InsertLaw := by
  intro p tree s a n ha fresh
  have known : p.seen a := by
    apply s.known
    cases ha with
    | inl eq => exact .inl (eq.symm ▸ s.tip)
    | inr r => exact .inr r
  let ⟨miss, nodes⟩ := SharedNodes.insertLaw _ _ s.nodes a n known fresh
  have h := share s ha fresh nodes
  refine ⟨miss, h, ?_⟩
  intro eq lt
  subst a
  exact push s fresh lt h

-- Cutting retains the concrete tree and all segment entries. Strict parent
-- order keeps the writer prefix through t closed under writer parents.
theorem cut {id size p st t} (h : Tracks id size p st) (ht : p.writer t) :
    Tracks id size (p.cut t) st := by
  let ⟨a, hit, alloc, good⟩ := h
  have s := good.shape
  refine ⟨a, hit, alloc, ?_, good.tiles, ?_⟩
  · refine ⟨s.nodes, ⟨ht, Nat.le_refl _⟩, fun _ _ r => r, ?_,
      fun _ w => w.2, ?_, ?_⟩
    · intro u live
      cases live with
      | inl w => exact s.known u (.inl w.1)
      | inr r => cases r
    · intro x hx b hb
      refine ⟨fun r => False.elim r, ?_⟩
      intro w
      let ⟨wb, lt, only⟩ := (s.parent x hx b hb).2 w.1
      exact ⟨⟨wb, Nat.le_trans (Nat.le_of_lt lt) w.2⟩, lt,
        fun m hm eq c hc wc => only m hm eq c hc wc.1⟩
    · intro x hx c hc wc
      let ⟨w, lt⟩ := s.child x hx c hc wc.1
      exact ⟨⟨w, Nat.le_trans (Nat.le_of_lt lt) wc.2⟩, lt⟩
  · intro seg mem u hu
    let ⟨e, found, write, _⟩ := good.entries seg mem u hu
    exact ⟨e, found, fun w => write w.1, fun r => False.elim r⟩

end WriterNodes
