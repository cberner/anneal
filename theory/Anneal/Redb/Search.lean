-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Contents
public import Anneal.Redb.Decode

@[expose] public section

namespace Anneal.Redb

/-- The first separator greater than or equal to the query selects the
child on its left. With no such separator, visit the last child. -/
def route (ord : KeyOrder) (q : Bytes) : List PageNo → List Bytes → Option PageNo
  | [p], [] => some p
  | p :: ps, k :: ks => if ord.lt k q then route ord q ps ks else some p
  | _, _ => none

/-- Lookup in a page snapshot. The outer option distinguishes failure
to complete a traversal (invalid bytes, missing page or fuel exhausted)
from a successful traversal that did not find the key. -/
def search (decode : Decoder) (ord : KeyOrder) (s : Store) (q : Bytes) :
    Nat → PageNo → Option (Option Bytes)
  | 0, _ => none
  | fuel + 1, p =>
    match s p with
    | none => none
    | some raw =>
      match decode raw with
      | none => none
      | some (.leaf xs) => some (lookup ord q xs)
      | some (.branch children keys) =>
        match route ord q children keys with
        | none => none
        | some child => search decode ord s q fuel child

/-- Routing in a row selects a live child whose lookup agrees with
the entire row. Fuel counts page visits along one path, so only
the height matters, even for a branch spanning many physical pages. -/
theorem Row.search_correct {fmt decode ord s h ps ks pages xs}
    (row : Row fmt decode ord s h ps ks pages xs) (q : Bytes) :
    ∀ fuel, h < fuel → ∃ p, route ord q ps ks = some p ∧
      search decode ord s q fuel p = some (lookup ord q xs) := by
  induction row with
  | @leaf p raw entries live read _ _ =>
    intro fuel enough
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ enough)
    | succ fuel =>
      refine ⟨p, rfl, ?_⟩
      simp only [search, live, read]
  | @join h p ps keys left right xs ys sep _ _ partition first rest =>
    intro fuel enough
    rw [lookup_partition partition q]
    cases cmp : ord.lt sep q with
    | false =>
      cases first fuel enough with
      | intro child witness =>
        have eq : p = child := Option.some.inj witness.1
        subst child
        refine ⟨p, ?_, witness.2⟩
        rw [route, cmp]
        rfl
    | true =>
      cases rest fuel enough with
      | intro child witness =>
        refine ⟨child, ?_, witness.2⟩
        rw [route, cmp]
        exact witness.1
  | @branch h p raw ps keys pages xs live read _ _ children =>
    intro fuel enough
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ enough)
    | succ fuel =>
      cases children fuel (Nat.lt_of_succ_lt_succ enough) with
      | intro child witness =>
        refine ⟨p, rfl, ?_⟩
        simp only [search, live, read, witness.1]
        exact witness.2

def get (fmt : Layout) (ord : KeyOrder) (s : Store) (root : Option PageNo)
    (q : Bytes) (fuel : Nat) : Option (Option Bytes) :=
  match root with
  | none => some none
  | some p => search (decodePage fmt) ord s q fuel p

/-- There is one bound, independent of the query, for all searches.
No insertion-order or page-placement hypothesis is needed. -/
theorem get_correct {fmt ord s root xs} (tree : ValidTree fmt ord s root xs) :
    ∃ height, ∀ q fuel, height < fuel →
      get fmt ord s root q fuel = some (lookup ord q xs) := by
  cases root with
  | none =>
    change xs = [] at tree
    subst xs
    exact ⟨0, fun _ _ _ => rfl⟩
  | some p =>
    cases tree with
    | intro h witness =>
      cases witness with
      | intro pages pair =>
        refine ⟨h, ?_⟩
        intro q fuel enough
        cases pair.2.search_correct q fuel enough with
        | intro child result =>
          have eq : p = child := Option.some.inj result.1
          subst child
          exact result.2

end Anneal.Redb
