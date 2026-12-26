-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Extents

@[expose] public section

namespace Anneal.Redb

/-!
A copy-on-write rebuild can reuse unchanged subtrees, allocate siblings,
pack them into branches and discard obsolete pages after publishing a
new root. Page writes must decode to the specified children or entries.
The caller proves partitioning for the newly chosen separator keys. A
row of siblings has a common height, so neither merging nor splitting
can accidentally introduce leaves at a different depth.
-/

def Apart (a b : List PageNo) : Prop :=
  ∀ p, p ∈ a → ¬p ∈ b

theorem UniquePages.append {a b} (left : UniquePages a) (right : UniquePages b)
    (apart : Apart a b) : UniquePages (a ++ b) := by
  induction left with
  | nil => exact right
  | @cons p ps fresh _ ih =>
    refine .cons ?_ (ih (fun q mem => apart q (.tail p mem)))
    intro h
    cases append_cases h with
    | inl mem => exact fresh mem
    | inr mem => exact apart p (.head _) mem

/-- The page lists record the resources held by the output row. Reusing
a subtree requires a check that it is separate from the other children.
Fresh roots need no separate disjointness or capacity premise. -/
inductive Rebuild (fmt : Layout) (ord : KeyOrder) :
    Store → Store → Nat → List PageNo → List Bytes → List PageNo → List Entry → Prop where
  | reuse {s h p pages xs}
      (old : Row fmt (decodePage fmt) ord s h [p] [] pages xs)
      (unique : UniquePages pages) :
      Rebuild fmt ord s s h [p] [] pages xs
  | leaf {s t u p xs raw}
      (alloc : PhysicalAllocation fmt s t p (leafBytes fmt xs.length (payloadBytes xs)))
      (write : Written t u p raw)
      (read : decodePage fmt raw = some (.leaf xs))
      (nonempty : xs ≠ []) (count : xs.length ≤ 65535)
      (widths : ∀ x, x ∈ xs → widthOk fmt.keyWidth x.1 ∧ widthOk fmt.valueWidth x.2)
      (sorted : Ascending ord xs) :
      Rebuild fmt ord s u 0 [p] [] [p] xs
  | siblings {s t u h p ps ks a b xs ys k}
      (first : Rebuild fmt ord s t h [p] [] a xs)
      (rest : Rebuild fmt ord t u h ps ks b ys)
      (apart : Apart a b) (partition : Separates ord xs k ys) :
      Rebuild fmt ord s u h (p :: ps) (k :: ks) (a ++ b) (xs ++ ys)
  | branch {s t u v h p ps ks pages xs raw}
      (children : Rebuild fmt ord s t h ps ks pages xs)
      (alloc : PhysicalAllocation fmt t u p (branchBytes fmt ks.length (ks.foldr (fun k n => k.length + n) 0)))
      (write : Written u v p raw)
      (read : decodePage fmt raw = some (.branch ps ks))
      (nonempty : ks ≠ []) (count : ks.length ≤ 65535)
      (widths : ∀ k, k ∈ ks → widthOk fmt.keyWidth k) :
      Rebuild fmt ord s v (h + 1) [p] [] (p :: pages) xs

theorem Rebuild.correct {fmt ord s t h ps ks pages xs}
    (build : Rebuild fmt ord s t h ps ks pages xs) :
    ExtendsStore s t ∧ UniquePages pages ∧ Row fmt (decodePage fmt) ord t h ps ks pages xs := by
  induction build with
  | reuse old unique => exact ⟨fun _ _ live => live, unique, old⟩
  | leaf alloc write read nonempty count widths sorted =>
    have space := allocation_write alloc.1 write
    exact ⟨space.1, .cons (by intro h; cases h) .nil,
      .leaf write.2.2 read ⟨nonempty, count, widths, space.2⟩ sorted⟩
  | siblings _ _ apart partition left right =>
    refine ⟨fun p raw live => right.1 p raw (left.1 p raw live),
      left.2.1.append right.2.1 apart, .join (left.2.2.frame ?_) right.2.2 partition⟩
    intro p mem
    cases left.2.2.live p mem with
    | intro raw live => exact Eq.trans (right.1 p raw live) live.symm
  | branch _ alloc write read nonempty count widths children =>
    have staged := children.2.2.stage alloc.1 write
    have space := allocation_write alloc.1 write
    exact ⟨fun p raw live => space.1 p raw (children.1 p raw live),
      .cons staged.1 children.2.1,
      .branch write.2.2 read ⟨nonempty, count, widths, space.2⟩ staged.2⟩

/-- Freeing unreferenced pages preserves the decoded tree after
publication. No ordering of the deferred frees is required. -/
inductive Retire (pages : List PageNo) : Store → Store → Prop where
  | done {s} : Retire pages s s
  | free {s t u p} (unused : ¬p ∈ pages) (release : Freed s t p)
      (later : Retire pages t u) : Retire pages s u

theorem Retire.preserves {pages s t} (free : Retire pages s t) :
    ∀ p, p ∈ pages → t p = s p := by
  induction free with
  | done => exact fun _ _ => rfl
  | free unused release _ ih =>
    intro p mem
    exact Eq.trans (ih p mem) (release.2.1 p (fun eq => unused (eq ▸ mem)))

theorem publish {fmt ord s t u h p pages xs}
    (build : Rebuild fmt ord s t h [p] [] pages xs) (free : Retire pages t u) :
    ValidTree fmt ord u (some p) xs :=
  ⟨h, pages, build.correct.2.1, build.correct.2.2.frame free.preserves⟩

/-- Allocation checks local to each builder suffice for the entire
replacement, including both sides of a split. -/
theorem Rebuild.physical {fmt ord s t h ps ks pages xs}
    (build : Rebuild fmt ord s t h ps ks pages xs)
    (store : PhysicalStore fmt s) : PhysicalStore fmt t := by
  induction build with
  | reuse _ _ => exact store
  | leaf alloc write _ _ _ _ _ => exact (store.allocate alloc).write write
  | siblings _ _ _ _ left right => exact right (left store)
  | branch _ alloc write _ _ _ _ children =>
    exact ((children store).allocate alloc).write write

theorem Retire.physical {fmt s t pages} (ops : Retire pages s t)
    (store : PhysicalStore fmt s) : PhysicalStore fmt t := by
  induction ops with
  | done => exact store
  | free _ release _ ih => exact ih (store.free release)

/-- On publication, every byte belongs to at most one reachable page,
even if the tree contains a mix of base and overflow allocations. -/
theorem Rebuild.no_overlap {fmt ord s t u h root pages xs}
    (build : Rebuild fmt ord s t h [root] [] pages xs) (retire : Retire pages t u)
    (store : PhysicalStore fmt s) {p q r i} (left : p ∈ pages) (right : q ∈ pages)
    (hp : InPage fmt p r i) (hq : InPage fmt q r i) : p = q := by
  have row := build.correct.2.2.frame retire.preserves
  cases row.live p left with
  | intro a ha =>
    cases row.live q right with
    | intro b hb => exact (retire.physical (build.physical store)).2 p q r i a b ha hb hp hq

private theorem padding_size : ∀ n, (List.replicate n (0 : UInt8)).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (padding_size n)

/-- A concrete first insert. The four header bytes and the single
fixed-width entry occupy seven bytes of a 4096-byte base page. -/
theorem first_leaf (ord : KeyOrder) :
    ∃ t, PhysicalStore fixed t ∧ ValidTree fixed ord t (some 0) [([3], [7,8])] := by
  let s : Store := fun _ => none
  let raw : Bytes := [1,0,1,0,3,7,8] ++ List.replicate 4089 0
  let t : Store := fun p => if p = 0 then some raw else none
  have len : raw.length = 4096 := by
    unfold raw
    rw [List.length_append, padding_size]
    rfl
  have base : PhysicalStore fixed s := by
    constructor
    · intro p bs h
      cases h
    · intro p q r i a b h
      cases h
  have alloc : PhysicalAllocation fixed s t 0 7 := by
    refine ⟨⟨rfl, ?_, raw, rfl, ?_⟩, ?_, ?_⟩
    · intro q ne
      exact ite_eq_right ne
    · rw [len]
      decide
    · intro bs eq
      have same := Option.some.inj (show some raw = some bs from eq)
      subst bs
      exact ⟨rfl, by decide, len.symm⟩
    · intro q r i a h
      cases h
  have write : Written t t 0 raw := ⟨⟨raw, rfl, rfl⟩, fun _ _ => rfl, rfl⟩
  have read : decodePage fixed raw = some (.leaf [([3], [7,8])]) := by
    have tag : readWord raw 0 1 = some 1 := by
      unfold readWord
      rw [len]
      rfl
    have count : readWord raw 2 2 = some 1 := by
      unfold readWord
      rw [len]
      rfl
    have key : readColumn raw (some 1) 1 4 4 = some ([[3]], 5) := by
      rw [readColumn]
      rw [len]
      rfl
    have value : readColumn raw (some 2) 1 4 5 = some ([[7,8]], 7) := by
      rw [readColumn]
      rw [len]
      rfl
    simp only [decodePage, tag, count, fixed, offsets, Nat.add_zero, key, value]
    rfl
  have build : Rebuild fixed ord s t 0 [0] [] [0] [([3], [7,8])] := by
    refine .leaf alloc write read (by intro h; cases h) (by decide) ?_ ?_
    · intro x mem
      cases mem with
      | head => exact ⟨rfl, rfl⟩
      | tail _ h => cases h
    · exact .cons (by intro y mem; cases mem) .nil
  exact ⟨t, build.physical base, publish build .done⟩

end Anneal.Redb
