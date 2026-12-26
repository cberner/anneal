-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetCallbacks

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

/-- Storage and protector obligations at the mapped sum.
The caller supplies the initial references and shared-borrow facts. -/
def Storage [UnitEntry] (a : Arguments) (s : StateTb) (fmt : Layout) (raw : Bytes) (n : Nat)
    (ids : List Nat) : Prop :=
  ∀ u parent child,
    Stable s (a.sum u parent child) →
    Ready a (a.sum u parent child) → Page (a.sum u parent child) a.handle fmt raw n →
    Ref (a.sum u parent child) indicesTy a.slice parent →
    Ref (a.sum u parent child) accessorStruct a.handle child →
    ∃ id ls ts t ready,
      promoteLocalToMemoryTb [closureTy] [live a.closure] [.seq [child]]
        (a.sum u parent child) 0 = .ok (closureTy, ⟨id,0⟩, ls, ts, t) ∧
      Loans (a.sum u parent child) a (a.site parent child id) ready fmt raw n ∧ ready t 0 ids

/-- Execute the pinned MIR from retained_after_removals entry to its
return instruction. The remaining interfaces concern single-frame
memory operations and the range measurement helper. Neither assumes
traversal, summation, checked arithmetic or the final result. -/
theorem execute [UnitEntry] {a : Arguments} {s : StateTb} {fmt : Layout} {raw : Bytes}
    {xs kept : List Entry} {ids : List Nat} {cut : Nat}
    (page : Page s a.handle fmt raw xs.length) (h : Ready a s)
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit) (len : ids.length = a.n.toNat)
    (edit : Retained.Erases 0 xs ids kept cut)
    (memory : Storage a s fmt raw xs.length ids)
    (contract : Measures fmt raw xs.length) :
    ∃ z, Steps selected (a.atInput s) (a.atResult z kept.length (payloadBytes kept)) ∧
      Restorable a s z ∧ Page z a.handle fmt raw xs.length := by
  let ⟨u, parent, child, setup, prior, range, captured⟩ := prepare h
  let ⟨id, ls, ts, t, ready, stored, loans, initial⟩ := memory u parent child prior
    (h.keep prior) (page.keep prior.toPreserve) range captured
  let m := a.site parent child id
  let calls := callbacks decoded fits small contract loans
  have enough : payloadBytes xs < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) fits.2.2.2) small
  have safe := Nat.lt_of_le_of_lt edit.summary.2.1 enough
  let post := fun last => ∃ clean, Steps selected last (a.atCount clean cut) ∧
    Restorable a (a.sum u parent child) clean ∧ Page clean a.handle fmt raw xs.length
  have finishSum : ∀ clean, (invariant (a.sum u parent child) a m ready fmt raw xs.length).released clean →
      ∃ last, m.finish clean cut = .step last ∧ post last := by
    intro clean ok
    let ⟨last, wr, done⟩ := finish a parent child id cut clean safe
    exact ⟨last, wr, clean, done, ok⟩
  let ⟨first, last, advanced, traversed, clean, endSum, still, leaf⟩ :=
    (erases (s := t) edit decoded fits small calls len initial post finishSum).1
  have invoke : Steps selected (a.sum u parent child) first := by
    refine Steps.one ?_
    rw [start a u t parent child id ls ts stored, advanced]
    rfl
  let ⟨z, after, keep⟩ := suffix contract leaf still.toReady decoded fits small len edit
  exact ⟨z, setup.thenDo (invoke.thenDo (Steps.thenDo traversed (endSum.thenDo after))),
    (still.keep keep).before prior, leaf.keep keep.toPreserve⟩

end Removals
