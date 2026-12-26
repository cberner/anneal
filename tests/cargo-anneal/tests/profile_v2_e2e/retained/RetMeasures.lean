-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetSum

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

structure Columns [UnitEntry] (fmt : Layout) (raw : Bytes) (n : Nat) : Prop where
  keys : Column lengthKeysId fmt raw n (Retained.keyPositions fmt raw n)
  values : ∀ base, Retained.keyPositions fmt raw n n = some base →
    Column lengthValuesId fmt raw n (Retained.valuePositions fmt raw n base)

/-- Execute length_of_pairs on the captured MIR, down to its two
independent per-column calls. The caller's access tag stays valid across
both reads, including the release of the first protected reborrow. -/
theorem lengthOfPairs [UnitEntry] {fmt : Layout} {raw : Bytes} {n : Nat}
    (columns : Columns fmt raw n) : Measures fmt raw n := by
  intro s v t i j amount k page shared below range bound fit measure
  let ⟨base, av, bv, start, vals, keys, eq⟩ := splitMeasurement range bound measure
  subst amount
  let p : Pair := ⟨k,v,t,i,j⟩
  let ⟨u, first, prior⟩ := getValues (p := p) (columns.values base start)
    page shared below range bound (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit) vals
  let ⟨z, second, next⟩ := getKeys (p := p) av columns.keys
    (page.keep prior.toPreserve) (shared.keep prior.toPreserve)
    (stillBelow prior below) range bound (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit) keys
  exact ⟨z, first.thenDo (second.thenDo (addColumns p z av bv fit)), prior.trans next⟩

theorem retained [UnitEntry] {a : Arguments} {s : StateTb} {fmt : Layout} {raw : Bytes}
    {xs : List Entry} {ids : List Nat}
    (page : Page s a.handle fmt raw xs.length) (h : Ready a s)
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit) (len : ids.length = a.n.toNat)
    (validIds : Retained.ValidIndices xs.length 0 ids)
    (memory : Storage a s fmt raw xs.length ids)
    (columns : Columns fmt raw xs.length) :
    ∃ kept cut z, Retained.Erases 0 xs ids kept cut ∧
      Steps selected (a.atInput s) (a.atResult z kept.length (payloadBytes kept)) ∧
      Restorable a s z ∧ Page z a.handle fmt raw xs.length := by
  let ⟨kept, cut, edit⟩ := Retained.erases_exist (xs := xs) (start := 0) (ids := ids)
    (by rw [Nat.zero_add]; exact validIds)
  let ⟨z, done⟩ := execute page h decoded fits small len edit memory (lengthOfPairs columns)
  exact ⟨kept, cut, z, edit, done⟩

end Removals
