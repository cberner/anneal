-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocFrame
import RelocUpdate

namespace Reloc
open Spec

-- Induction hypothesis for the child calls. A failed lookup still reads
-- the child root once. Nothing requires the map to contain its ancestors.
def Descent (k : Kind) (c : Config) (root : Data) (s : Store) (r : Plan)
    (v : View) : Prop :=
  ∀ m, Grants c s r v.pages → Agrees r v.pages (initial s) m →
    ∃ out, Effect s r v.pages m out ∧ (out v.root).reads = 1 ∧
      (r.request v.root = none → out = fetch m v.root) ∧
      Helper k r c root v.root m (r.request v.root) out

variable {k : Kind} {c : Config} {root : Data} {s : Store} {r : Plan}
    {p q : Page} {m : Memory} {b : Branch} {w : Window} {vs : List View}

theorem loopChildren (safe : CanRemove r p)
    (ready : w.Ready b (vs.map View.root))
    (calls : ∀ v, v ∈ vs → Descent k c root s r v)
    (grants : Grants c s r (vs.flatMap View.pages))
    (sep : (vs.flatMap View.pages).Pairwise separate)
    (fresh : Agrees r (vs.flatMap View.pages) (initial s) m) :
    ∃ mid buf, Effect s r (vs.flatMap View.pages) m mid ∧
      Loop k r c root p q b.raw b.n w.seen.length m
        (w.current b (vs.map View.root)) (finish r mid p q buf) ∧
      ∀ z, Agrees r (vs.flatMap View.pages) mid z →
        buf = w.expected b r z (vs.map View.root) ∧
        ∀ a, a ∈ vs.map View.root → (z a).reads = 1 := by
  induction vs generalizing m w with
  | nil =>
    refine ⟨m, w.current b [], unvisited s r m, ?_, ?_⟩
    · have e : w.seen.length = b.n + 1 := ready.count
      rw [e]
      exact stopLoop safe
    · intro z _
      have e : w.rest = [] := List.eq_nil_of_length_eq_zero ready.rest
      refine ⟨?_, fun a h => nomatch h⟩
      unfold Window.current
      rw [e]
      rfl
  | cons v vs ih =>
    rw [List.map_cons] at ready
    rw [List.flatMap_cons] at grants sep fresh
    have distinct := apart grants sep
    have first := grants.restrict (xs := v.pages)
      (fun _ h => List.mem_append_left _ h)
    have remaining := grants.restrict (xs := vs.flatMap View.pages)
      (fun _ h => List.mem_append_right _ h)
    obtain ⟨next, acted, once, _, run⟩ := calls v (.head _) m first fresh.left
    have stay := acted.frame.right distinct
    have tail := (splitPairs sep).1
    obtain ⟨mid, buf, later, loop, bytes⟩ := ih (ready.advance (r.request v.root))
      (fun u h => calls u (.tail v h)) remaining tail (fresh.right.trans stay)
    rw [Window.pushed] at loop
    rw [List.flatMap_cons, List.map_cons]
    refine ⟨mid, buf, Effect.join distinct acted later, ?_, ?_⟩
    · have valid := b.valid v.root (by
        rw [ready.split]
        exact List.mem_append_right _ (.head _))
      refine nextLoop b.bound ready.pos valid ready.read run ?_ loop
      cases h : r.request v.root with
      | none => exact Window.skip
      | some a =>
        have grant := first.reserved v.root (.head _) a h
        exact ready.write grant.1
    · intro z hz
      have keep := (later.frame.left distinct).trans hz.left
      have rd : (z v.root).reads = 1 := by
        rw [keep v.root (Or.inl (.head _))]
        exact once
      obtain ⟨eq, visits⟩ := bytes z hz.right
      refine ⟨eq.trans (Window.pushExpected rd), ?_⟩
      intro a h
      rcases List.mem_cons.mp h with e | h
      · rw [e]; exact rd
      · exact visits a h

theorem branchChildren (safe : CanRemove r p)
    (roots : b.ps = vs.map View.root)
    (calls : ∀ v, v ∈ vs → Descent k c root s r v)
    (grants : Grants c s r (vs.flatMap View.pages))
    (sep : (vs.flatMap View.pages).Pairwise separate)
    (fresh : Agrees r (vs.flatMap View.pages) (initial s) m) :
    ∃ mid buf, Effect s r (vs.flatMap View.pages) m mid ∧
      Loop k r c root p q b.raw b.n 0 m b.raw (finish r mid p q buf) ∧
      ∀ z, Agrees r (vs.flatMap View.pages) mid z →
        buf = b.output r z ∧ ∀ a, a ∈ b.ps → (z a).reads = 1 := by
  have ready := Window.ready b
  rw [roots] at ready
  obtain ⟨mid, buf, acted, loop, bytes⟩ :=
    loopChildren (p := p) (q := q) safe ready calls grants sep fresh
  rw [← roots, Window.initial] at loop
  refine ⟨mid, buf, acted, loop, ?_⟩
  intro z hz
  have h := bytes z hz
  rw [← roots, Window.final] at h
  exact h

end Reloc
