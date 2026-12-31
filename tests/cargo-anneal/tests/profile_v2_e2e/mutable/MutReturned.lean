-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutDeleteSpec
import OldGuard
import ScanRead
import ScanUniqueFields

namespace MutCursor
open Spec TreeFlow TreeFlow.RemovePath
open Scan (Data ok absent present)

theorem key_reads {fixed : Bool} {g : Scan.Guard} {page key : Bytes}
    (slice : Fields.Slice page g.keyLo g.keyHi key)
    (bound : page.length < 2 ^ 64) (typed : Point.typed fixed key) :
    KeyReads fixed g page key := by
  have le : key.length ≤ g.keyHi := by rw [slice.size]; exact Nat.le_add_left _ _
  have fits := Nat.lt_of_le_of_lt (Nat.le_trans le slice.bound) bound
  have full : Fields.Slice key 0 key.length key :=
    ⟨(Nat.zero_add _).symm, Nat.le_refl _,
      by rw [List.drop_zero, Nat.sub_zero, List.take_length]⟩
  refine ⟨?_, ?_, ?_, Point.decode fixed key typed⟩
  · exact Update.readSlice fixed _ _
      (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))) full fits
  · exact Update.readSlice fixed _ _
      (.jump rfl (.call rfl (.jump rfl (.done rfl rfl)))) slice bound
  · exact Update.readSlice fixed _ _
      (.jump rfl (.call rfl (.jump rfl (.done rfl rfl)))) slice bound

-- The scan path and deletion plan independently identify the old
-- leaf. Decode that page once to equate the two slot witnesses.
theorem old_pair {a i t x n p e} (grant : Granted a i t x n p)
    (op : p.job.Open p.dir i.db)
    (row : Scan.ReadsRow a.cfg i.db x.tip n e) : OldPair a i p n e := by
  obtain ⟨page, xs, read, fields, _, slot⟩ := row
  have same := op.saved
  rw [grant.leaf, read] at same
  cases Option.some.inj same
  obtain ⟨bytes, loaded, other⟩ := Fields.leaf_fields
    (c := a.cfg) (s := i.db) (p := p.job.a.p) (xs := p.job.xs)
    (grant.base.1.2.2 _ _ op.whereAt)
  rw [op.saved] at loaded
  cases Option.some.inj loaded
  have rows := Scan.sameLeaf fields other
  rw [rows] at slot
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp slot
  have slices : Scan.Slices (p.guard n) p.job.a.page e := by
    unfold Plan.guard
    rw [grant.cfg, ← eq]
    exact other.entry lt
  have typed : Point.typed a.fixed e.1 := by
    have key := slices.1
    unfold Plan.guard at key
    rw [grant.cfg] at key
    exact Scan.Read.sized a.types.1 key
  have count : LeafEdit.count p.job.a.page = p.job.xs.length := other.header.count.read
  refine ⟨op.saved, slot, slices, key_reads slices.1 other.header.length typed,
    ?_, ?_, Update.returnedAt (fun _ => a.types) _ other slot⟩
  · unfold Plan.guard LeafEdit.valueAt LeafEdit.keyAt
    rw [grant.cfg, count]
    rfl
  · unfold Plan.guard LeafEdit.valueAt LeafEdit.keyAt
    rw [grant.cfg, count]
    rfl

end MutCursor
