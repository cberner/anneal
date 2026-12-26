-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Decode

@[expose] public section

namespace Anneal.Redb

/-!
Page numbers of different orders can name overlapping storage. Model an
address by its region and byte offset from the region's first data page,
as in PageNumber::address_range in tree_store/page_store/base.rs. The
file layer must map regions to disjoint, sufficiently large ranges and
check the file offsets for overflow. These predicates do not establish
checksum validity or recover data from a damaged file.
-/

def pageOrder (p : PageNo) : Nat := Nat.div p 576460752303423488

def pageCapacity (fmt : Layout) (p : PageNo) : Nat :=
  fmt.pageSize * Nat.pow 2 (pageOrder p)

def InPage (fmt : Layout) (p : PageNo) (region offset : Nat) : Prop :=
  let size := pageCapacity fmt p
  let start := Nat.mod p 1048576 * size
  region = Nat.mod (Nat.div p 1048576) 1048576 ∧
    start ≤ offset ∧ offset < start + size

def PageShape (fmt : Layout) (p : PageNo) (raw : Bytes) : Prop :=
  pageNumber p = p ∧ pageOrder p ≤ 20 ∧ pageCapacity fmt p = raw.length

/-- Assign at most one live page to each address. In particular, the
store must reject allocations inside a live overflow page. -/
def PhysicalStore (fmt : Layout) (s : Store) : Prop :=
  (∀ p raw, s p = some raw → PageShape fmt p raw) ∧
    ∀ p q r i a b, s p = some a → s q = some b →
      InPage fmt p r i → InPage fmt q r i → p = q

theorem PhysicalStore.capacity {fmt s} (store : PhysicalStore fmt s)
    {p raw} (live : s p = some raw) :
    pageCapacity fmt p = raw.length :=
  (store.1 p raw live).2.2

/-- A single order-one page starting at index zero also owns the first
byte of the order-zero page at index one. Distinct numbers alone cannot
justify writing the latter. -/
theorem overlapping_numbers (s : Store) (a b : Bytes)
    (whole : s 576460752303423488 = some a) (part : s 1 = some b) :
    ¬ PhysicalStore fixed s := by
  intro store
  have eq := store.2 _ _ 0 4096 _ _ whole part
    ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩
  exact (by decide : (576460752303423488 : Nat) ≠ 1) eq

/-- Allocate enough space at a canonical, legal order. The allocator
must choose a range free of every previously live page. -/
def PhysicalAllocation (fmt : Layout) (s t : Store) (p : PageNo) (n : Nat) : Prop :=
  Allocated s t p n ∧ (∀ raw, t p = some raw → PageShape fmt p raw) ∧
    ∀ q r i raw, s q = some raw → InPage fmt p r i → ¬InPage fmt q r i

theorem PhysicalStore.allocate {fmt s t p n} (store : PhysicalStore fmt s)
    (alloc : PhysicalAllocation fmt s t p n) : PhysicalStore fmt t := by
  have frame := alloc.1.2.1
  constructor
  · intro q raw live
    cases Nat.decEq q p with
    | isTrue h =>
      subst q
      exact alloc.2.1 _ live
    | isFalse h => exact store.1 q raw (Eq.trans (frame q h).symm live)
  · intro x y r i a b left right hx hy
    cases Nat.decEq x p with
    | isTrue ex =>
      subst x
      cases Nat.decEq y p with
      | isTrue ey => exact ey.symm
      | isFalse ey => exact False.elim (alloc.2.2 y r i b (Eq.trans (frame y ey).symm right) hx hy)
    | isFalse ex =>
      have old := Eq.trans (frame x ex).symm left
      cases Nat.decEq y p with
      | isTrue ey =>
        subst y
        exact False.elim (alloc.2.2 x r i a old hy hx)
      | isFalse ey => exact store.2 x y r i a b old (Eq.trans (frame y ey).symm right) hx hy

/-- Releasing a page or replacing its contents without resizing can
only remove addresses from the set of live allocations. -/
theorem PhysicalStore.restrict {fmt s t} (store : PhysicalStore fmt s)
    (kept : ∀ p raw, t p = some raw → ∃ old, s p = some old ∧ old.length = raw.length) :
    PhysicalStore fmt t := by
  constructor
  · intro p raw live
    cases kept _ _ live with
    | intro old prev =>
      have shape := store.1 _ _ prev.1
      exact ⟨shape.1, shape.2.1, Eq.trans shape.2.2 prev.2⟩
  · intro p q r i a b left right
    cases kept _ _ left with
    | intro x hx =>
      cases kept _ _ right with
      | intro y hy => exact store.2 p q r i x y hx.1 hy.1

theorem PhysicalStore.write {fmt s t p raw} (store : PhysicalStore fmt s)
    (write : Written s t p raw) : PhysicalStore fmt t := by
  apply store.restrict
  intro q bs live
  cases Nat.decEq q p with
  | isTrue h =>
    subst q
    have eq := Option.some.inj (Eq.trans live.symm write.2.2)
    subst bs
    exact write.1
  | isFalse h => exact ⟨bs, Eq.trans (write.2.1 q h).symm live, rfl⟩

theorem PhysicalStore.free {fmt s t p} (store : PhysicalStore fmt s)
    (free : Freed s t p) : PhysicalStore fmt t := by
  apply store.restrict
  intro q bs live
  cases Nat.decEq q p with
  | isTrue h =>
    subst q
    rw [free.2.2] at live
    cases live
  | isFalse h => exact ⟨bs, Eq.trans (free.2.1 q h).symm live, rfl⟩

end Anneal.Redb
