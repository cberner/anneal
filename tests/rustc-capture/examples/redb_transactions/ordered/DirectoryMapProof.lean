-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DirectoryMapClient
import TreeStorageProof

namespace MVCC.DirectoryMap
open TableBytes TreeStorage Spec

variable {c : Config} {s t : MVCC.Store} {r : Root} {h : Nat} {v : Option View}
  {extra : Links} {name : Blob}

theorem depth {x : View} (ok : WellFormedTree c (store s) h x) :
    h < x.rows.length := by
  induction h generalizing x with
  | zero => exact Nat.pos_of_ne_zero (fun eq =>
      (Tree.tree_laws _ _ _ _ ok).1 (List.length_eq_zero_iff.mp eq))
  | succ h ih =>
    obtain ⟨vs, ks, _, branch, _, eq, _, _, kids⟩ := ok
    cases vs with
    | nil => cases branch.2.2.1
    | cons a vs =>
      cases vs with
      | nil =>
        have size : 1 = ks.length + 1 := branch.2.2.1
        exact False.elim (branch.1 (List.length_eq_zero_iff.mp
          (Nat.succ.inj size.symm)))
      | cons b rest =>
        have ha := ih (kids a (.head _))
        have hb := ih (kids b (.tail _ (.head _)))
        rw [eq, Tree.contents_cons, Tree.contents_cons, List.length_append,
          List.length_append]
        exact Nat.add_le_add ha (Nat.le_trans (Nat.succ_pos h)
          (Nat.le_trans hb (Nat.le_add_right _ _)))

theorem lookupTree (ok : Holds c s r h v) : entries c s r = some (rows v) := by
  cases r with
  | none =>
    cases v with
    | none => rfl
    | some _ => cases ok.1
  | some b =>
    cases v with
    | none => cases ok.1
    | some x =>
      rw [entries, ok.1.1, address (rootFacts ok.2.1).1, ite_eq_left rfl,
        ok.1.2.2, Decode.reconstruct ok.2.1, ite_eq_left (depth ok.2.1)]
      rfl

-- Keep the branch and the leaf that supplied each descriptor, even
-- when no global directory invariant is available at a private cut.
def Found (c : Config) (extra : Links) (s : MVCC.Store) (r : Root)
    (e : Spec.Entry) :=
  ∃ p raw xs, Visit (links c extra) s (seed r) 0 p ∧ s p = some raw ∧
    node c raw = some (.leaf xs) ∧ e ∈ xs

def Path (c : Config) (extra : Links) (s : MVCC.Store) (r : Root) (p : Page) :=
  Visit (links c extra) s (seed r) 0 (number p)

theorem branchPath {p : Page} {ps ks} (parent : Path c extra s r p)
    (page : readPage c (store s) p = some (.branch ps ks)) :
    ∀ q, q ∈ ps → Path c extra s r q := by
  intro q child
  cases image : s (number p) with
  | none => unfold readPage store at page; rw [image] at page; cases page
  | some bytes =>
    rw [here image] at page
    exact .child parent image (.inl ⟨rfl, ps, ks, q, page, child, rfl⟩)

def Along (c : Config) (extra : Links) (s t : MVCC.Store) (r : Root)
    (n : Nat) (p : Page) :=
  readTree c (store t) n p = readTree c (store s) n p ∧
  ∀ x, readTree c (store s) n p = some x →
    ∀ e, e ∈ x.rows → Found c extra s r e

theorem forest {n : Nat} {ps : List Page}
    (ih : ∀ p, p ∈ ps → Along c extra s t r n p) :
    readChildren (readTree c (store t) n) ps =
      readChildren (readTree c (store s) n) ps ∧
    ∀ xs, readChildren (readTree c (store s) n) ps = some xs →
      ∀ e, e ∈ contents xs → Found c extra s r e := by
  induction ps with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro xs result e mem
    cases result
    cases mem
  | cons p ps tail =>
    let ⟨same, found⟩ := ih p (.head _)
    let ⟨kept, rest⟩ := tail (fun q h => ih q (.tail _ h))
    rw [readChildren, readChildren, same, kept]
    refine ⟨rfl, ?_⟩
    intro xs result e mem
    cases a : readTree c (store s) n p with
    | none => rw [a] at result; cases result
    | some x =>
      rw [a] at result
      cases b : readChildren (readTree c (store s) n) ps with
      | none => rw [b] at result; cases result
      | some ys =>
        rw [b] at result
        cases result
        rw [Tree.contents_cons] at mem
        exact (List.mem_append.mp mem).elim (found x a e) (rest ys b e)

theorem walk (f : Frame (links c extra) (seed r) s t) (n : Nat)
    {p : Page} (visited : Path c extra s r p) : Along c extra s t r n p := by
  induction n generalizing p with
  | zero => exact ⟨rfl, fun _ eq => nomatch eq⟩
  | succ n ih =>
    have same : readPage c (store t) p = readPage c (store s) p := by
      unfold readPage store
      rw [f (number p) ⟨0, visited⟩]
    unfold Along
    rw [readTree, readTree, same]
    cases page : readPage c (store s) p with
    | none => exact ⟨rfl, fun _ eq => nomatch eq⟩
    | some item =>
      cases item with
      | leaf xs =>
        refine ⟨rfl, ?_⟩
        intro x eq e mem
        cases eq
        cases image : s (number p) with
        | none => unfold readPage store at page; rw [image] at page; cases page
        | some bytes =>
          rw [here image] at page
          exact ⟨_, bytes, xs, visited, image, page, mem⟩
      | branch ps ks =>
        let ⟨equal, seen⟩ := forest
          (fun q h => ih (branchPath visited page q h))
        dsimp only
        rw [equal]
        refine ⟨rfl, ?_⟩
        intro x result e mem
        cases a : readChildren (readTree c (store s) n) ps with
        | none => rw [a] at result; cases result
        | some ys =>
          rw [a] at result
          cases result
          exact seen ys a e mem

theorem source (f : Frame (links c extra) (seed r) s t) :
    entries c t r = entries c s r ∧
    ∀ xs, entries c s r = some xs →
      ∀ e, e ∈ xs → Found c extra s r e := by
  cases r with
  | none =>
    refine ⟨rfl, ?_⟩
    intro xs eq e mem
    cases eq
    cases mem
  | some b =>
    rw [entries, entries]
    by_cases canonical : number (atPage b.page) = b.page
    · have start : Path c extra s (some b) (atPage b.page) :=
        .root ⟨b, rfl, canonical.symm⟩
      let ⟨equal, seen⟩ := walk f b.count start
      rw [ite_eq_left canonical, ite_eq_left canonical, equal]
      refine ⟨rfl, ?_⟩
      intro xs result e mem
      cases a : readTree c (store s) b.count (atPage b.page) with
      | none => rw [a] at result; cases result
      | some x => rw [a] at result; cases result; exact seen x a e mem
    · rw [ite_eq_right canonical, ite_eq_right canonical]
      exact ⟨rfl, fun _ eq => nomatch eq⟩

theorem located {k value : Bytes} {xs : List Spec.Entry}
    (found : lookup k xs = some value) : (k, value) ∈ xs := by
  induction xs with
  | nil => cases found
  | cons e xs ih =>
    rcases e with ⟨key, v⟩
    rw [lookup] at found
    by_cases eq : k = key
    · rw [ite_eq_left eq] at found
      cases found
      rw [eq]
      exact .head _
    · rw [ite_eq_right eq] at found
      exact .tail _ (ih found)

theorem start {p : Nat} (root : seed ((resolve c name s r).getD none) p) :
    Visit (links c extra) s (seed r) 1 p := by
  obtain ⟨b, binding, address⟩ := root
  unfold resolve at binding
  cases e : entries c s r with
  | none => rw [e] at binding; cases binding
  | some xs =>
    rw [e] at binding
    change ((lookup (encode name) xs).bind read).getD none = some b at binding
    cases found : lookup (encode name) xs with
    | none => rw [found] at binding; cases binding
    | some value =>
      rw [found] at binding
      change (read value).getD none = some b at binding
      cases parsed : read value with
      | none => rw [parsed] at binding; cases binding
      | some table =>
        rw [parsed] at binding
        change table = some b at binding
        rw [binding] at parsed
        have self : Frame (links c extra) (seed r) s s := fun _ _ => rfl
        obtain ⟨_, raw, rows, here, bytes, leaf, row⟩ :=
          (source self).2 xs e _ (located found)
        exact .child here bytes (.inr (.inl ⟨rfl, rfl, rows, _, b, leaf, row,
          parsed, address⟩))

theorem downstream {p : Nat}
    (reach : Reach (children c) s (seed ((resolve c name s r).getD none)) p) :
    Reach (links c extra) s (seed r) p := by
  rcases reach with ⟨_, visit⟩
  refine ⟨1, ?_⟩
  induction visit with
  | root first => exact start first
  | child _ image edge parent =>
    exact .child parent image (.inl ⟨rfl, edge.2⟩)

theorem law : Law := by
  intro c extra name s r
  refine ⟨?_, ?_, fun _ => downstream⟩
  · intro h v valid
    have eq := lookupTree valid
    exact ⟨eq, by rw [resolve, eq]; rfl⟩
  · intro t kept
    unfold resolve
    rw [(source kept).1]

end MVCC.DirectoryMap
