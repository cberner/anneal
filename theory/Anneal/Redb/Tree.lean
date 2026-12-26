-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.PageStore
public import Init.Data.Nat.Div.Basic

@[expose] public section

namespace Anneal.Redb

/-!
Structural specification for redb c64caaa41b960e0daa5bb3e06e91f88387c39dda.
See docs/design.md (leaf and branch pages), src/tree_store/btree_pack.rs
(check_tree) and src/tree_store/btree_base.rs (the occupancy policy).
The decoder is a parameter so each width combination can use the same
invariant. Proving that the Rust accessors realize this decoder is a
separate obligation.
-/

abbrev Entry := Bytes × Bytes

/-- Strict order on logical keys. Distinct byte strings may compare equal.
The separator can be a prefix that is never deserialized as a key. -/
structure KeyOrder where
  lt : Bytes → Bytes → Bool
  irrefl : ∀ k, lt k k = false
  asymm : ∀ x y, lt x y = true → lt y x = false
  le_lt : ∀ x y z, lt y x = false → lt y z = true → lt x z = true
  lt_le : ∀ x y z, lt x y = true → lt z y = false → lt x z = true

structure Layout where
  pageSize : Nat
  positive : 0 < pageSize
  keyWidth : Option Nat
  valueWidth : Option Nat

def offsets (width : Option Nat) (count : Nat) : Nat :=
  match width with
  | some _ => 0
  | none => 4 * count

def widthOk (width : Option Nat) (bs : Bytes) : Prop :=
  match width with
  | some size => bs.length = size
  | none => True

def leafBytes (fmt : Layout) (n payload : Nat) : Nat :=
  4 + offsets fmt.keyWidth n + offsets fmt.valueWidth n + payload

def branchBytes (fmt : Layout) (n payload : Nat) : Nat :=
  8 + 24 * (n + 1) + offsets fmt.keyWidth n + payload

/-- A split is never required for a singleton, which can occupy a larger
allocation. The merge threshold is a deletion policy, not a lower bound
on the occupancy of every reachable page. -/
def NeedsSplit (fmt : Layout) (n payload : Nat) : Prop :=
  1 < n ∧ (fmt.pageSize < leafBytes fmt n payload ∨ 65535 < n)

def BelowMergeThreshold (fmt : Layout) (n payload : Nat) : Prop :=
  leafBytes fmt n payload < Nat.div fmt.pageSize 3

theorem no_singleton_split (fmt : Layout) (payload : Nat) :
    ¬NeedsSplit fmt 1 payload :=
  fun h => Nat.lt_irrefl 1 h.1

inductive Page where
  | leaf (entries : List Entry)
  | branch (children : List PageNo) (separators : List Bytes)

abbrev Decoder := Bytes → Option Page

def payloadBytes (entries : List Entry) : Nat :=
  entries.foldr (fun e total => e.1.length + e.2.length + total) 0

def LeafFits (fmt : Layout) (bytes : Bytes) (xs : List Entry) : Prop :=
  xs ≠ [] ∧ xs.length ≤ 65535 ∧
  (∀ x, x ∈ xs → widthOk fmt.keyWidth x.1 ∧ widthOk fmt.valueWidth x.2) ∧
  leafBytes fmt xs.length (payloadBytes xs) ≤ bytes.length

def BranchFits (fmt : Layout) (bytes : Bytes) (keys : List Bytes) : Prop :=
  keys ≠ [] ∧ keys.length ≤ 65535 ∧
  (∀ k, k ∈ keys → widthOk fmt.keyWidth k) ∧
  branchBytes fmt keys.length (keys.foldr (fun k n => k.length + n) 0) ≤ bytes.length

inductive Ascending (ord : KeyOrder) : List Entry → Prop where
  | nil : Ascending ord []
  | cons {x xs} (before : ∀ y, y ∈ xs → ord.lt x.1 y.1 = true)
      (tail : Ascending ord xs) : Ascending ord (x :: xs)

def Separates (ord : KeyOrder) (left : List Entry) (sep : Bytes)
    (right : List Entry) : Prop :=
  (∀ x, x ∈ left → ord.lt sep x.1 = false) ∧
  (∀ y, y ∈ right → ord.lt sep y.1 = true)

theorem append_cases {α : Type} {x : α} {xs ys : List α} (h : x ∈ xs ++ ys) :
    x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons a as ih =>
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ mem =>
      cases ih mem with
      | inl l => exact Or.inl (.tail a l)
      | inr r => exact Or.inr r

theorem Ascending.join {ord : KeyOrder} {xs ys : List Entry} {sep : Bytes}
    (left : Ascending ord xs) (right : Ascending ord ys)
    (partition : Separates ord xs sep ys) : Ascending ord (xs ++ ys) := by
  induction left with
  | nil => exact right
  | @cons x tail before sorted ih =>
    apply Ascending.cons
    · intro y mem
      cases append_cases mem with
      | inl l => exact before y l
      | inr r => exact ord.le_lt x.1 sep y.1 (partition.1 x (.head _)) (partition.2 y r)
    · exact ih ⟨fun y h => partition.1 y (.tail x h), partition.2⟩

/-- A nonempty row of subtrees, indexed by common height, root pages,
intervening separators, every page visited, and in-order bindings. A join
adds a sibling at the same height. A branch wraps a row with at least
one separator. Hence a branch always has at least two children. -/
inductive Row (fmt : Layout) (decode : Decoder) (ord : KeyOrder) (store : Store) :
    Nat → List PageNo → List Bytes → List PageNo → List Entry → Prop where
  | leaf {p raw xs}
      (live : store p = some raw) (read : decode raw = some (.leaf xs))
      (fits : LeafFits fmt raw xs) (sorted : Ascending ord xs) :
      Row fmt decode ord store 0 [p] [] [p] xs
  | join {h p ps keys left right xs ys sep}
      (first : Row fmt decode ord store h [p] [] left xs)
      (rest : Row fmt decode ord store h ps keys right ys)
      (partition : Separates ord xs sep ys) :
      Row fmt decode ord store h (p :: ps) (sep :: keys) (left ++ right) (xs ++ ys)
  | branch {h p raw ps keys pages xs}
      (live : store p = some raw) (read : decode raw = some (.branch ps keys))
      (fits : BranchFits fmt raw keys)
      (children : Row fmt decode ord store h ps keys pages xs) :
      Row fmt decode ord store (h + 1) [p] [] (p :: pages) xs

inductive UniquePages : List PageNo → Prop where
  | nil : UniquePages []
  | cons {p ps} (fresh : ¬p ∈ ps) (unique : UniquePages ps) : UniquePages (p :: ps)

/-- Finite derivations exclude cycles. Uniqueness excludes shared children.
The empty tree has no root and no bindings. -/
def WellFormedTree (fmt : Layout) (decode : Decoder) (ord : KeyOrder)
    (store : Store) (root : Option PageNo) (entries : List Entry) : Prop :=
  match root with
  | none => entries = []
  | some p => ∃ h pages, UniquePages pages ∧ Row fmt decode ord store h [p] [] pages entries

theorem Row.sorted {fmt decode ord s h ps keys pages xs}
    (r : Row fmt decode ord s h ps keys pages xs) : Ascending ord xs := by
  induction r with
  | leaf _ _ _ sorted => exact sorted
  | join _ _ sep left right => exact left.join right sep
  | branch _ _ _ _ children => exact children

theorem WellFormedTree.sorted {fmt decode ord s root xs}
    (valid : WellFormedTree fmt decode ord s root xs) : Ascending ord xs := by
  cases root with
  | none =>
    change xs = [] at valid
    subst xs
    exact .nil
  | some p =>
    cases valid with
    | intro h witness =>
      cases witness with
      | intro pages pair => exact pair.2.sorted

private theorem in_left {α : Type} {x : α} {xs : List α} (ys : List α)
    (h : x ∈ xs) : x ∈ xs ++ ys := by
  induction h with
  | head => exact .head _
  | tail a _ ih => exact .tail a ih

private theorem in_right {α : Type} {x : α} (xs : List α) {ys : List α}
    (h : x ∈ ys) : x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons a _ ih => exact .tail a ih

/-- Mutating unrelated pages preserves every decoded subtree and its height. -/
theorem Row.frame {fmt decode ord s t h ps keys pages xs}
    (r : Row fmt decode ord s h ps keys pages xs)
    (agree : ∀ p, p ∈ pages → t p = s p) :
    Row fmt decode ord t h ps keys pages xs := by
  induction r with
  | leaf live read fits sorted =>
    exact .leaf (Eq.trans (agree _ (.head _)) live) read fits sorted
  | join _ _ sep left right =>
    exact .join (left (fun p hp => agree p (in_left _ hp)))
      (right (fun p hp => agree p (in_right _ hp))) sep
  | branch live read fits _ children =>
    exact .branch (Eq.trans (agree _ (.head _)) live) read fits
      (children (fun p hp => agree p (.tail _ hp)))

/-- Root growth after a split. The allocation and byte-level obligations
are explicit: the new root must decode correctly and be disjoint from
both equal-height subtrees, which must also be disjoint from each other. -/
theorem split_root {fmt decode ord s h p l r ls rs xs ys sep raw}
    (left : Row fmt decode ord s h [l] [] ls xs)
    (right : Row fmt decode ord s h [r] [] rs ys)
    (partition : Separates ord xs sep ys)
    (unique : UniquePages (p :: (ls ++ rs)))
    (live : s p = some raw) (read : decode raw = some (.branch [l, r] [sep]))
    (fits : BranchFits fmt raw [sep]) :
    WellFormedTree fmt decode ord s (some p) (xs ++ ys) :=
  ⟨h + 1, _, unique, .branch live read fits (.join left right partition)⟩

/-- Root contraction when two sibling leaves have been packed into one.
A sparse leaf alone does not imply that the combined payload fits. -/
theorem merge_leaves {fmt decode ord s p xs ys sep raw}
    (left : Ascending ord xs) (right : Ascending ord ys)
    (partition : Separates ord xs sep ys)
    (live : s p = some raw) (read : decode raw = some (.leaf (xs ++ ys)))
    (fits : LeafFits fmt raw (xs ++ ys)) :
    WellFormedTree fmt decode ord s (some p) (xs ++ ys) := by
  have fresh : ¬p ∈ ([] : List PageNo) := by
    intro h
    cases h
  exact ⟨0, [p], .cons fresh .nil, .leaf live read fits (left.join right partition)⟩

theorem Row.live {fmt decode ord s h roots keys pages xs}
    (row : Row fmt decode ord s h roots keys pages xs) :
    ∀ p, p ∈ pages → ∃ raw, s p = some raw := by
  induction row with
  | @leaf p raw xs live _ _ _ =>
    intro q mem
    cases mem with
    | head => exact ⟨raw, live⟩
    | tail _ impossible => cases impossible
  | join _ _ _ left right =>
    intro q mem
    cases append_cases mem with
    | inl h => exact left q h
    | inr h => exact right q h
  | @branch h p raw ps keys pages xs live _ _ _ children =>
    intro q mem
    cases mem with
    | head => exact ⟨raw, live⟩
    | tail _ m => exact children q m

/-- While building a replacement branch, fresh allocations and writes to
those allocations cannot disturb the old row. The allocator can return
any page satisfying its contract, regardless of the requested capacity. -/
theorem Row.stage {fmt decode ord s t u h roots keys pages xs p n bs}
    (row : Row fmt decode ord s h roots keys pages xs)
    (alloc : Allocated s t p n) (write : Written t u p bs) :
    ¬p ∈ pages ∧ Row fmt decode ord u h roots keys pages xs := by
  have fresh : ¬p ∈ pages := by
    intro mem
    cases row.live p mem with
    | intro _ eq =>
      rw [alloc.1] at eq
      cases eq
  refine ⟨fresh, row.frame ?_⟩
  intro q mem
  have ne : q ≠ p := fun eq => fresh (eq ▸ mem)
  exact Eq.trans (write.2.1 q ne) (alloc.2.1 q ne)

/-- Split with a concrete allocation and write of the new root. Derive
freshness of the root and preservation of both children from the store
contract. Only the pre-existing subtrees need disjointness evidence. -/
theorem allocate_split_root {fmt decode ord s t u h p l r ls rs xs ys sep raw}
    (left : Row fmt decode ord s h [l] [] ls xs)
    (right : Row fmt decode ord s h [r] [] rs ys)
    (partition : Separates ord xs sep ys) (unique : UniquePages (ls ++ rs))
    (alloc : Allocated s t p (branchBytes fmt 1 sep.length))
    (write : Written t u p raw) (read : decode raw = some (.branch [l, r] [sep]))
    (width : widthOk fmt.keyWidth sep) :
    WellFormedTree fmt decode ord u (some p) (xs ++ ys) := by
  have staged := (Row.join left right partition).stage alloc write
  have budget := (allocation_write alloc write).2
  have fits : BranchFits fmt raw [sep] := by
    have ne : [sep] ≠ [] := by intro eq; cases eq
    have count : 1 ≤ 65535 := by decide
    refine ⟨ne, count, ?_, budget⟩
    intro k mem
    cases mem with
    | head => exact width
    | tail _ impossible => cases impossible
  exact ⟨h + 1, _, .cons staged.1 unique, .branch write.2.2 read fits staged.2⟩

end Anneal.Redb
