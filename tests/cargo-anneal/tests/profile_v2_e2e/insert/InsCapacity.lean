-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsSpill
public import InsCompare

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s : StateTb} {f : Inspect} {id n : Nat} {t : TbTagVal} {raw : Bytes}

abbrev seen (f : Inspect) (s : StateTb) (id n : Nat) :=
  outer.atPc s 2 3 0 (f.capacitySlots (slot id) unset (word n) unset dead) f.clean

abbrev max (f : Inspect) (s : StateTb) (id n : Nat) :=
  outer.atPc s 2 4 0 (f.capacitySlots (slot id) unset (word n) dead (word 65535)) f.clean

abbrev testMax (f : Inspect) (s : StateTb) (id : Nat) (yes : Bool) :=
  outer.atPc s 2 4 1 (f.capacitySlots (slot id) (flag yes) unset dead unset) f.clean

abbrev afterMax (f : Inspect) (s : StateTb) (id : Nat) (yes : Bool) :=
  outer.atPc s 2 (if yes then 5 else 6) 0 (f.capacitySlots (slot id) unset unset dead unset) f.clean

theorem firstCount (access : Owner s id f.d.fmt raw n) (below : Below s.nextFrameId s.tbState.frames)
    (loan : Shared s leaf (addr id) t) :
    ∃ u, Steps prog (f.promoted s id t) (f.seen u id n) ∧ Stable s u := by
  letI : Removals.UnitEntry := ⟨2⟩
  let st := f.promoted s id t
  have eq : Stable s st := overlay _ _
  have seenCount : ∃ u, Steps prog st (f.seen u id n) ∧ Stable st u := by
    exact Removals.getCount (outer := outer) (owner := 2) (tys := body_2.locals)
      (src := 2) (i := 9) (dst := 15) (target := 3)
      (ls := f.capacitySlots (slot id) unset unset unset dead) (ts := f.clean)
      (access.page.header.keep eq.toPreserve) below (loan.keep eq.toPreserve)
      rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨u,steps,prior⟩ := seenCount
  exact ⟨u,steps,eq.trans prior⟩

theorem widen (f : Inspect) (s : StateTb) (id n : Nat) :
    Steps prog (f.seen s id n) (f.max s id n) :=
  Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem bound (f : Inspect) (s : StateTb) (id : Nat) (fit : Fits n) :
    Steps prog (f.max s id n) (f.testMax s id (decide (65535 ≤ n))) := by
  have hi : Fits 65535 := by unfold Fits; decide
  exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inr (.inr rfl)) rfl rfl (geq fit hi)) rfl rfl rfl rfl rfl)

theorem capacity (access : Owner s id f.d.fmt raw n) (below : Below s.nextFrameId s.tbState.frames)
    (loan : Shared s leaf (addr id) t) :
    ∃ u, Steps prog (f.promoted s id t) (f.afterMax u id (decide (65535 ≤ n))) ∧
      Stable s u := by
  let ⟨u,seenCount,prior⟩ := firstCount access below loan
  have fit : Fits n := Nat.lt_of_le_of_lt access.page.header.fit (by decide)
  have branch : ∀ yes, Steps prog (f.testMax u id yes) (f.afterMax u id yes) := by
    intro yes
    cases yes <;> exact Steps.one rfl
  exact ⟨u,seenCount.thenDo ((f.widen u id n).thenDo
    ((f.bound u id fit).thenDo (branch _))),prior⟩

end Insert.Inspect
