-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderProof
import Anneal.Redb.Contents

namespace MVCC.Readers

open Anneal.Redb

-- Instantiate the abstract map at the M3 interface (#141). The user
-- root names the directory. For a fixed typed table,
-- resolve uses the M3 directory lookup at that root. Nothing requires
-- the current database header to continue naming it.
def Represents (fmt : Layout) (decode : Decoder) (ord : KeyOrder)
    (store : Store) (resolve : Root → Option Root)
    (s : Snapshot (Contents ord)) :=
  ∃ table, resolve s.root = some table ∧
    WellFormedTree fmt decode ord store (table.map TreeRoot.page) s.data.entries

variable {fmt : Layout} {decode : Decoder} {ord : KeyOrder} {store : Store}
  {resolve : Root → Option Root} {r : Readers (Contents ord)}

theorem open_table (hd : Header (Contents ord)) (good : Valid r)
    (rep : Represents fmt decode ord store resolve (latest hd).user) :
    ∃ t g, acquire r hd = some t ∧ t.active r.next = some g ∧
      (first r) ∈ g.users ∧
      let u := attach t r.next g .table
      Valid u ∧ Has u r.next ⟨t.next, .table⟩ (latest hd).user ∧
        ∀ s, Has u r.next ⟨t.next, .table⟩ s →
          Represents fmt decode ord store resolve s := by
  have laws := law.2.2 _ r good
  let ⟨t, acq, ht, htRep⟩ := laws.1 hd _ rep
  let ⟨g, hg, mem, snap⟩ := ht.2.2.1
  have added := (law.2.2 _ t ht.1).2.1 r.next g (first r) .table hg mem
    True.intro
  refine ⟨t, g, acq, hg, mem, added.1, ?_, ?_⟩
  · rw [← snap]
    exact added.2.1
  · intro s hs
    rw [Has.unique hs added.2.1]
    exact htRep _ ⟨g, hg, mem, rfl⟩

-- Regression clients exercise the empty slot, a shared ID, the last
-- dependent release and a read served out of the secondary slot.
def emptyMap (order : KeyOrder) : Contents order := ⟨[], .nil⟩

theorem first_acquisition (order : KeyOrder) :
    acquire empty (initial (emptyMap order)) =
      some (install empty ⟨0, none, emptyMap order⟩) :=
  opened _ _

theorem two_readers (s : Snapshot (Contents ord)) :
    let a := install empty s
    let b := install a s
    let c := release b 0 ⟨s, [⟨0, .transaction⟩]⟩ ⟨0, .transaction⟩
    count b s.id = 2 ∧ count c s.id = 1 ∧ Has c 1 (first a) s := by
  intro a b c
  have firstLive := installed (empty_valid (Map := Contents ord)) s
  have secondLive := installed firstLive.1 s
  have h : b.active 0 = some ⟨s, [⟨0, .transaction⟩]⟩ := rfl
  have removed := released secondLive.1 h ⟨0, .transaction⟩
  have countTwo : count b s.id = 2 := by
    rw [secondLive.2.2.2.2.1.1, firstLive.2.2.2.2.1.1]
    rfl
  have down : count b s.id = count c s.id + 1 := removed.2.2.2.2.2.2.1
  rw [countTwo] at down
  exact ⟨countTwo, Nat.succ.inj down.symm,
    removed.2.1 1 _ _ secondLive.2.2.1 (.inl (by decide))⟩

theorem through_iterator (s : Snapshot (Contents ord)) :
    let a := install empty s
    let t := attach a 0 ⟨s, [⟨0, .transaction⟩]⟩ .table
    let u := attach t 0 ⟨s, [⟨1, .table⟩, ⟨0, .transaction⟩]⟩ .ownedRange
    let g := Registration.mk s [⟨2, .ownedRange⟩, ⟨1, .table⟩, ⟨0, .transaction⟩]
    let v := release u 0 g ⟨0, .transaction⟩
    let w := release v 0 ⟨s, [⟨2, .ownedRange⟩, ⟨1, .table⟩]⟩ ⟨1, .table⟩
    Has w 0 ⟨2, .ownedRange⟩ s ∧
      (release w 0 ⟨s, [⟨2, .ownedRange⟩]⟩ ⟨2, .ownedRange⟩).active 0 = none :=
  ⟨⟨⟨s, [⟨2, .ownedRange⟩]⟩, rfl, .head _, rfl⟩, rfl⟩

-- Close the three parents, then keep either half of the owned pair.
-- Neither traversal direction can release the registration until
-- the last returned object has also been dropped.
def closeUser {Map : Type} (r : Readers Map) (h : Handle) :=
  match r.active 0 with
  | some g => release r 0 g h
  | none => r

def looking {Map : Type} (s : Snapshot Map) :=
  let tx := install empty s
  attach tx 0 ⟨s, [⟨0, .transaction⟩]⟩ .table

theorem keep_value (s : Snapshot (Contents ord)) :
    let g := Registration.mk s [⟨1, .table⟩, ⟨0, .transaction⟩]
    let u := collect (looking s) 0 g [.value]
    let v := closeUser (closeUser u ⟨0, .transaction⟩) ⟨1, .table⟩
    receive (looking s) 0 g .point = some u ∧
    Has v 0 ⟨2, .value⟩ s ∧
    (closeUser v ⟨2, .value⟩).active 0 = none :=
  ⟨rfl, ⟨⟨s, [⟨2, .value⟩]⟩, rfl, .head _, rfl⟩, rfl⟩

theorem keep_either (s : Snapshot (Contents ord)) (back keepKey : Bool) :
    let table := Registration.mk s [⟨1, .table⟩, ⟨0, .transaction⟩]
    let iter := attach (looking s) 0 table .ownedRange
    let g := extended (looking s) table .ownedRange
    let u := collect iter 0 g [.value, .value]
    let v := closeUser (closeUser u ⟨0, .transaction⟩) ⟨1, .table⟩
    let pair := closeUser v ⟨2, .ownedRange⟩
    let kept : Handle := ⟨if keepKey then 3 else 4, .value⟩
    let w := closeUser pair ⟨if keepKey then 4 else 3, .value⟩
    receive iter 0 g (.row back) = some u ∧
    Has w 0 kept s ∧ (closeUser w kept).active 0 = none := by
  intro table iter g u v pair kept w
  refine ⟨?_, ⟨⟨s, [kept]⟩, ?_, .head _, rfl⟩, ?_⟩
  · rw [receive, decoded]; rfl
  · cases keepKey <;> rfl
  · cases keepKey <;> rfl

-- Drop the original transaction, then use its last table to name
-- a table on a second registration of the very same version. The
-- count falls even on success. The new table protects only reader 2.
theorem by_value (s : Snapshot (Contents ord)) :
    let a := closeUser (looking s) ⟨0, .transaction⟩
    let b := install a s
    let tx := Registration.mk s [⟨2, .transaction⟩]
    let u := collect b 2 tx (Untyped.kinds .found)
    ∃ t, Untyped.consume u 0 ⟨1, .table⟩ = some t ∧
      count b s.id = 2 ∧ count t s.id = 1 ∧ t.active 0 = none ∧
      Has t 2 ⟨3, .untyped⟩ s := by
  intro a b tx u
  have one := installed (empty_valid (Map := Contents ord)) s
  have two := attached one.1 (show (install empty s).active 0 =
    some ⟨s, [⟨0, .transaction⟩]⟩ from rfl) .table
  have three : Valid a := (released two.1 (i := 0)
    (g := ⟨s, [⟨1, .table⟩, ⟨0, .transaction⟩]⟩) rfl ⟨0, .transaction⟩).1
  have pin := installed three s
  let ⟨t, done, result⟩ := Untyped.law _ b pin.1 2 tx 0 ⟨s, [⟨1, .table⟩]⟩
    ⟨1, .table⟩ .found rfl rfl (.head _) (by intro h; cases h)
  have counts : count b s.id = 2 := by
    rw [pin.2.2.2.2.1.1]
    change 0 + (if s.id = s.id then 1 else 0) + 0 + 1 = 2
    rw [ite_eq_left rfl]
  have last : t.active 0 = none ∧ Removes (count b s.id) (count t s.id) :=
    result.countChange
  have eq := last.2.1
  rw [counts] at eq
  exact ⟨t, done, counts, Nat.succ.inj eq.symm, last.1, result.result _ (.head _)⟩

-- The point constructor for a second ordinary table transfers the
-- same guard. It cannot use a single attachment to forge a value or
-- create a range associated with the selected table.
theorem otherTable (h : Law) (r : Readers (Contents ord)) (hr : r.Valid)
    (i : Nat) (g : Registration (Contents ord)) (n : Nat)
    (live : r.active i = some g) (table : ⟨n, .otherTable⟩ ∈ g.users) :
    Delivered r i g .point ∧ ¬dependent .otherTable .value ∧
    ¬dependent .otherTable .ownedRange ∧ dependent .otherTable .otherOwnedRange ∧
    strong [⟨n, .otherTable⟩] = strong [⟨n, .table⟩] ∧
    strong [⟨n, .otherOwnedRange⟩] = strong [⟨n, .ownedRange⟩] :=
  ⟨(h.2.2 _ r hr).2.2.2 i g _ .point live table rfl, fun e => e, fun e => e,
    True.intro, rfl, rfl⟩

theorem secondary (slots : Bool → Version (Contents ord)) :
    acquire empty ⟨slots, false, true⟩ = some (install empty (slots true).user) :=
  opened _ _

end MVCC.Readers
