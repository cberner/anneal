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

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.ReadTree

variable {s u : StateTb} {aid id t r : Nat} {tree tree' : Tree}

theorem no_beq {x y : Nat} (ne : x ≠ y) : Nat.beq x y = false := by
  cases h : Nat.beq x y with
  | true => exact False.elim (ne (Nat.eq_of_beq_eq_true h))
  | false => rfl

private theorem root_first (top : Topology r tree) :
    ∃ tail, tree.map MiriTopoNode.tag = r :: tail := by
  induction top with
  | root => exact ⟨[], rfl⟩
  | child _ _ _ ih =>
    let ⟨xs, head⟩ := ih
    rw [insert_domain, head]
    exact ⟨_, rfl⟩

theorem agree {other len : Nat}
    (left : Live s.tbState aid r len tree) (right : Live s.tbState aid other len tree') :
    r = other ∧ tree = tree' := by
  let ⟨_, eq, _⟩ := left.2
  let ⟨_, eq', _⟩ := right.2
  rw [eq] at eq'
  cases eq'
  let ⟨xs, h⟩ := root_first left.1
  let ⟨ys, h'⟩ := root_first right.1
  rw [h] at h'
  cases h'
  exact ⟨rfl, rfl⟩

theorem moveOrigins {a : Allocation}
    (found : findAllocation aid s.mem.allocations = some a)
    (src : Live s.tbState aid r a.bytes.length tree)
    (dst : Live u.tbState aid r a.bytes.length tree')
    (other : ∀ i, i ≠ aid → miriFindAllocTree? i u.tbState.allocTrees =
      miriFindAllocTree? i s.tbState.allocTrees) : Origins s u := by
  intro i q b ys old live
  cases Nat.decEq i aid with
  | isTrue eq =>
    subst i
    rw [found] at old
    cases old
    cases (agree src live).1
    exact ⟨_,dst⟩
  | isFalse ne =>
    let ⟨segs,eq,cover⟩ := live.2
    exact ⟨ys,live.1,segs,(other i ne).trans eq,cover⟩

theorem transfer {a : Allocation}
    (found : findAllocation aid s.mem.allocations = some a)
    (src : Live s.tbState aid r a.bytes.length tree)
    (dst : Live u.tbState aid r a.bytes.length tree')
    (mem : u.mem = s.mem) (fresh : s.nextTag ≤ u.nextTag)
    (bounds : ∀ n, Known tree' n → n < u.nextTag)
    (keep : ∀ n, Known tree n → Known tree' n)
    (other : ∀ i, i ≠ aid → miriFindAllocTree? i u.tbState.allocTrees =
      miriFindAllocTree? i s.tbState.allocTrees)
    {child : Bool} (h : Tag s id t child) : Tag u id t child := by
  let ⟨b, q, old, find, live, ok, tag, smaller, neq⟩ := h
  cases Nat.decEq id aid with
  | isTrue same =>
    subst id
    rw [found] at find
    cases find
    let ⟨h1, h2⟩ := agree src ok
    cases h1
    cases h2
    exact ⟨a, r, tree', by rw [mem, found], live, dst, keep t tag, bounds, neq⟩
  | isFalse ne =>
    let ⟨segs, eq, cover⟩ := ok.2
    exact ⟨b, q, old, by rw [mem, find], live, ⟨ok.1, segs, (other id ne).trans eq, cover⟩,
      tag, fun n hn => Nat.lt_of_lt_of_le (smaller n hn) fresh, neq⟩

theorem tags_same {child : Bool}
    (mem : u.mem = s.mem) (trees : u.tbState.allocTrees = s.tbState.allocTrees)
    (fresh : s.nextTag ≤ u.nextTag) (h : Tag s aid t child) : Tag u aid t child := by
  let ⟨a, r, old, find, live, ok, tag, smaller, neq⟩ := h
  let ⟨segs, eq, cover⟩ := ok.2
  exact ⟨a, r, old, by rw [mem, find], live, ⟨ok.1, segs, by rw [trees, eq], cover⟩,
    tag, fun n hn => Nat.lt_of_lt_of_le (smaller n hn) fresh, neq⟩

private theorem bound_append {xs : List Nat} {n : Nat} (h : ∀ m, m ∈ xs → m < n) :
    ∀ m, m ∈ (xs ++ [n]) → m < n + 1 := by
  induction xs with
  | nil =>
    intro m hm
    cases hm with
    | head => exact Nat.lt_succ_self _
    | tail _ empty => cases empty
  | cons x xs ih =>
    intro m hm
    cases hm with
    | head => exact Nat.lt_succ_of_lt (h x (.head _))
    | tail _ rem => exact ih (fun k hk => h k (.tail _ hk)) m rem

theorem child_bounds {n : Nat} (h : ∀ m, Known tree m → m < n) (parent : Nat) :
    ∀ m, Known (miriInsertChildTopo tree parent n) m → m < n + 1 := by
  unfold Known
  rw [insert_domain]
  exact bound_append h

end Anneal.MirWp.ReadState
