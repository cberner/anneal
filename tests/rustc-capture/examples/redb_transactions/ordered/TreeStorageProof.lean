-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeStorageClient
import TableBytesProof

namespace MVCC.TreeStorage
open Spec TableBytes

variable {c : Config} {s t : MVCC.Store} {r : Root} {h k : Nat}
  {v u : Option View} {x : View} {p : Page}

theorem rootFacts (valid : WellFormedTree c (store s) h x) :
    x.root.valid ∧ Live s (number x.root) := by
  have physical : ∃ used, storedPage c (store s) x.root used := by
    cases h with
    | zero =>
      let ⟨_, _, _, _, _, _, _, placed⟩ := valid
      exact ⟨_, placed⟩
    | succ _ =>
      let ⟨_, _, raw, ok, _⟩ := valid
      exact ⟨raw, ok.2.2.2.2.1⟩
  obtain ⟨_, ok, _, _, atRoot, _⟩ := physical
  refine ⟨ok, ?_⟩
  unfold store at atRoot
  cases e : s (number x.root) with
  | none => rw [e] at atRoot; cases atRoot
  | some raw => exact ⟨raw, e⟩

theorem here {raw : Blob} (found : s (number p) = some raw) :
    readPage c (store s) p = node c raw := by
  unfold readPage store
  rw [found]
  rfl

theorem allPages {roots : Roots} (valid : WellFormedTree c (store s) h x)
    (root : Reach (children c) s roots (number x.root)) (p : Page)
    (mem : p ∈ x.pages) :
    Reach (children c) s roots (number p) ∧ Live s (number p) ∧
    atPage (number p) = p := by
  induction h generalizing x p with
  | zero =>
    have rootOK := rootFacts valid
    rw [View.pages, valid.1] at mem
    rw [(List.mem_cons.mp mem).resolve_right List.not_mem_nil]
    exact ⟨root, rootOK.2, address rootOK.1⟩
  | succ h ih =>
    have rootOK := rootFacts valid
    obtain ⟨vs, ks, used, branch, _, _, below, _, kids⟩ := valid
    cases mem with
    | head => exact ⟨root, rootOK.2, address rootOK.1⟩
    | tail _ rest =>
      rw [below] at rest
      obtain ⟨child, has, within⟩ := List.mem_flatMap.mp rest
      obtain ⟨role, visited⟩ := root
      obtain ⟨raw, image⟩ := rootOK.2
      have parsed := Decode.branch branch (Decode.roots kids)
      rw [here image] at parsed
      have edge : children c role (number x.root) raw role (number child.root) :=
        ⟨rfl, _, ks, child.root, parsed, List.mem_map.mpr ⟨_, has, rfl⟩, rfl⟩
      exact ih (kids child has) ⟨role, .child visited image edge⟩ p within

theorem agrees (held : Holds c s r h v) :
    v.map View.root = index r := by
  cases r <;> cases v
  · rfl
  · cases held.1
  · cases held.1
  · unfold index
    simp only [Option.map_some, held.1.1, address (rootFacts held.2.1).1]

theorem decodeTree_eq (held : Holds c s r h v) (n : Nat) (room : h < n) :
    decodeTree c s r n = some v := by
  cases r <;> cases v
  · rfl
  · cases held.1
  · cases held.1
  · rw [decodeTree, held.1.1, address (rootFacts held.2.1).1,
      Decode.reconstruct held.2.1, ite_eq_left room]
    rfl

theorem one (a : Holds c s r h v) (b : Holds c s r k u) :
    h = k ∧ v = u := by
  have eq := (agrees a).trans (agrees b).symm
  cases v <;> cases u
  · exact ⟨a.2.trans b.2.symm, rfl⟩
  · cases eq
  · cases eq
  · let ⟨height, same⟩ := (Decode.law.2.2 _ _ _ _ a.2.1).2 _ _ b.2.1
      (Option.some.inj eq)
    exact ⟨height, congrArg some same⟩

theorem rootVisit (held : Holds c s r h (some x)) :
    seed r (number x.root) := by
  cases r with
  | none => cases held.1
  | some b => exact ⟨b, rfl, held.1.1⟩

theorem reached (held : Holds c s r h (some x)) (p : Page) (mem : p ∈ x.pages) :
    Reach (children c) s (seed r) (number p) ∧ Live s (number p) ∧
    atPage (number p) = p :=
  allPages held.2.1 ⟨0, .root (rootVisit held)⟩ p mem

theorem kept (held : Holds c s r h v) (frame : Frame (children c) (seed r) s t) :
    Holds c t r h v := by
  cases v with
  | none => exact ⟨held.1, held.2⟩
  | some x =>
    refine ⟨held.1, ?_, held.2.2⟩
    have keep := (Tree.tree_laws _ _ _ _ held.2.1).2.2.2
    apply keep
    intro p mem
    unfold store
    rw [frame _ (reached held p mem).1]

theorem law : Law := by
  intro c s r h v valid
  refine ⟨decodeTree_eq valid, fun _ _ => one valid, fun _ => kept valid, ?_⟩
  intro u eq
  subst v
  exact reached valid

end MVCC.TreeStorage
