-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CowProof
import Anneal.Redb.Extents

namespace MVCC.Pages
open Anneal.Redb
variable {fmt : Layout} {p q r i : Nat} {s : MVCC.Store} {raw : Blob}

-- Relate the order-zero page indices in M1 to byte offsets inside
-- each region, in the logical store used by the M3 tree contracts.
theorem bytes (fmt : Layout) (p r i : Nat) :
    InPage fmt p r i ↔ r = (page p).region ∧
      fmt.pageSize * (page p).start ≤ i ∧ i < fmt.pageSize * (page p).stop := by
  change (r = (page p).region ∧
    (page p).index * (fmt.pageSize * 2 ^ (page p).order) ≤ i ∧
    i < (page p).index * (fmt.pageSize * 2 ^ (page p).order) +
      fmt.pageSize * 2 ^ (page p).order) ↔ _
  unfold M1.Page.start M1.Page.stop
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm]

theorem Separate.noOverlap (sep : Separate p q) (left : InPage fmt p r i)
    (right : InPage fmt q r i) : False := by
  let ⟨pr, pl, ph⟩ := (bytes _ _ _ _).mp left
  let ⟨qr, ql, qh⟩ := (bytes _ _ _ _).mp right
  cases sep with
  | inl ne => exact ne (pr.symm.trans qr)
  | inr apart =>
    cases apart with
    | inl h =>
      exact Nat.not_le_of_lt ph (Nat.le_trans (Nat.mul_le_mul_left _ h) ql)
    | inr h =>
      exact Nat.not_le_of_lt qh (Nat.le_trans (Nat.mul_le_mul_left _ h) pl)

theorem Physical.store (h : Physical fmt.pageSize s) : PhysicalStore fmt s := by
  constructor
  · intro x bs read
    let ⟨number, valid, sized⟩ := h.2.1 _ _ read
    exact ⟨number, valid.2.1, sized⟩
  · intro x y region offset a b ax by' hx hy
    cases Nat.decEq x y with
    | isTrue eq => exact eq
    | isFalse ne =>
      exact False.elim ((h.2.2 _ _ ⟨_, ax⟩ ⟨_, by'⟩ ne).noOverlap hx hy)

theorem Fresh.allocate (f : Fresh s p) (shape : Shape fmt.pageSize p raw)
    (n : Nat) (fits : n ≤ raw.length) :
    PhysicalAllocation fmt s (put s p (some raw)) p n := by
  refine ⟨⟨f.vacant, fun _ ne => away _ _ ne, raw, atPut _ _ _, fits⟩, ?_, ?_⟩
  · intro bs eq
    rw [atPut] at eq
    rw [← Option.some.inj eq]
    exact ⟨shape.1, shape.2.1.2.1, shape.2.2⟩
  · intro x region offset bs read hp
    exact (f x ⟨bs, read⟩).noOverlap hp

open Cow

theorem update {c : Scope} {h : Heap}
    (ok : Safe c h) (test : Own c h p)
    (sized : capacity c.size p = raw.length) :
    Written h.store (overwrite h p raw).store p raw ∧
    Preserves c.links c.roots h.store (overwrite h p raw).store := by
  let ⟨old, read⟩ := (ok.exclusive test).2.2.1
  have len := (ok.physical.2.1 p old read).2.2
  exact ⟨⟨⟨old, read, len.symm.trans sized⟩, fun _ ne => away _ _ ne,
    atPut _ _ _⟩, (ok.write test sized).2.preserves ok.covered⟩

theorem freed {c : Scope} {h : Heap}
    (ok : Safe c h) (test : h.ledger.retire p = some .freed) :
    Freed h.store (release h p).store p ∧
    Preserves c.links c.roots h.store (release h p).store :=
  ⟨⟨(ok.exclusive ((ok.immediate _).mp test)).2.2.1, fun _ ne => away _ _ ne,
    atPut _ _ _⟩, (ok.free test).2.preserves ok.covered⟩

-- Even with a collision at every filter bit, a free followed by a stale
-- hit cannot give permission. Different page numbers need not be apart.
theorem stale (n p : Nat) :
    let l := ((Ledger.empty n).insert (fun _ => 0) p).remove p
    l.bits 0 = true ∧ l.uncommitted (fun _ => 0) p = some false := by
  dsimp only [Ledger.remove, Ledger.insert, Ledger.empty]
  rw [Ledger.test]
  simp

theorem overflow (live : Live s 576460752303423488) : ¬ Fresh s 1 := by
  intro f
  have sep := f _ live
  exact sep.noOverlap (fmt := fixed) (r := 0) (i := 4096)
    ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩

-- A one-byte directory entry points at a user leaf. Role 0 decodes
-- the directory and role 1 treats all bytes as user data. Page 0 is
-- a directory in the first store and a leaf after reuse. Its old
-- target, page 1, can then disappear despite the identical byte.
def typed : Links := fun role _ raw next q =>
  role = 0 ∧ next = 1 ∧ (raw = [1] ∧ q = 1 ∨ raw = [0] ∧ q = 0)

def former : MVCC.Store := fun p =>
  if p = 0 then some [1] else if p = 1 then some [2] else none

def reused : MVCC.Store := fun p =>
  if p = 0 then some [1] else if p = 2 then some [0] else none

theorem fromNew {role p : Nat} (h : Visit typed reused (fun q => q = 2) role p) :
    (role = 0 ∧ p = 2) ∨ (role = 1 ∧ p = 0) := by
  induction h with
  | root atRoot => exact .inl ⟨rfl, atRoot⟩
  | child _ read edge ih =>
    let ⟨src, dst, entry⟩ := edge
    cases ih with
    | inr leaf => exact False.elim ((by decide : 0 ≠ 1) (src.symm.trans leaf.1))
    | inl dir =>
      rw [dir.2] at read
      have byte : some ([0] : Blob) = _ := read
      rw [← Option.some.inj byte] at entry
      cases entry with
      | inl invalid => exact False.elim ((by decide : ([0] : Blob) ≠ [1]) invalid.1)
      | inr valid => exact .inr ⟨dst, valid.2⟩

theorem changedRole :
    former 0 = reused 0 ∧ Reach typed former (fun q => q = 0) 1 ∧
    Reach typed reused (fun q => q = 2) 0 ∧
    ¬Reach typed reused (fun q => q = 2) 1 ∧ reused 1 = none := by
  refine ⟨rfl, ⟨1, .child (p := 0) (raw := [1]) (.root rfl) rfl
    ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩⟩,
    ⟨1, .child (p := 2) (raw := [0]) (.root rfl) rfl ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩⟩,
    ?_, rfl⟩
  rintro ⟨_, path⟩
  exact (fromNew path).elim (fun h => (by decide : 1 ≠ 2) h.2)
    (fun h => (by decide : 1 ≠ 0) h.2)

end MVCC.Pages
