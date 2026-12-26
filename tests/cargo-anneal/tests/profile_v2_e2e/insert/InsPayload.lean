-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsSubtract

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


abbrev beforeVal (f : Inspect) (s : StateTb) (id free : Nat) :=
  outer.atPc s 2 18 3 (f.deltaAt id free unset (Borrowed.word f.d.keyLen.toNat) dead unset unset) f.clean

abbrev valInput (f : Inspect) (s : StateTb) (id free : Nat) (t : TbTagVal) :=
  outer.atPc s 2 18 4 (f.deltaAt id free unset (Borrowed.word f.d.keyLen.toNat) dead unset (live f.d.v))
    (f.deltaTags .none t)

abbrev valResult (f : Inspect) (s : StateTb) (id free : Nat) :=
  outer.atPc s 2 19 0 (f.deltaAt id free unset (Borrowed.word f.d.keyLen.toNat) dead
    (Borrowed.word f.d.valLen.toNat) unset) f.clean

abbrev payload (f : Inspect) := f.d.keyLen.toNat + f.d.valLen.toNat

abbrev summed (f : Inspect) (s : StateTb) (id free : Nat) :=
  outer.atPc s 2 20 3 (f.deltaAt id free (Borrowed.word f.payload) dead dead dead dead) f.clean

variable {f : Inspect} {s : StateTb}

theorem valBytes (h : Ref s bytes f.d.v f.vt) (below : Below s.nextFrameId s.tbState.frames)
    (id free : Nat) :
    ∃ z, Steps prog (f.keyResult s id free) (f.valResult z id free) ∧ Stable s z := by
  have init : Steps prog (f.keyResult s id free) (f.beforeVal s id free) :=
    Steps.move rfl (Steps.move rfl (Steps.one rfl))
  have lent : ∃ u t, Steps prog (f.beforeVal s id free) (f.valInput u id free t) ∧
      Stable s u ∧ Ref u bytes f.d.v t := by
    exact borrow (src := 6) (dst := 41) (ts' := f.deltaTags .none)
      h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,step,keep,child⟩ := lent
  let st := f.valInput u id free t
  have eq : Stable u st := overlay _ _
  let prior := keep.trans eq
  let ⟨z,tested,after⟩ := bytesLen (child.keep eq.toPreserve) (Make.limitBelow prior below) 40
  have valid : Fits f.d.valLen.toNat := u64_toNat_lt _
  rw [Removals.emitted valid] at tested
  refine ⟨z,init.thenDo (step.thenDo (Steps.one ?_)),prior.trans after⟩
  exact eval_core (s'' := z) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl tested (write_at valid.valid rfl rfl rfl rfl)

theorem addPair (f : Inspect) (s : StateTb) (id free : Nat) (small : Fits f.payload) :
    Steps prog (f.valResult s id free) (f.summed s id free) := by
  let a := f.d.keyLen.toNat
  let b := f.d.valLen.toNat
  let start := outer.atPc s 2 19 1 (f.deltaAt id free unset (Borrowed.word a) dead (Borrowed.word b) dead) f.clean
  let mid := outer.atPc s 2 20 1 (f.deltaAt id free (Borrowed.word f.payload) (Borrowed.word a) dead (Borrowed.word b) dead)
    f.clean
  have x : Fits a := u64_toNat_lt _
  have y : Fits b := u64_toNat_lt _
  refine Steps.move (t := start) rfl (Steps.thenDo (t := mid) ?_ (Steps.move rfl (Steps.one rfl)))
  let active := fun bb pc pair => outer.atPc s 2 bb pc
    (f.idle id ++ [Borrowed.word free,dead,dead,dead,dead,dead,dead,unset,unset,
      Borrowed.word a,dead,Borrowed.word b,dead,pair] ++ tail29.drop 14) f.clean
  refine Steps.move (t := active 19 2 (live (Removals.okVal f.payload))) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl
      (Removals.checked (.inr rfl) rfl rfl (Fits.add x y small)) small.pair rfl rfl rfl rfl
  refine Steps.move (t := active 20 0 (.partialTuple [some (usize f.payload),none])) rfl ?_
  exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl small.valid rfl rfl rfl rfl)

theorem sumLengths (key : Ref s bytes f.d.k f.kt) (value : Ref s bytes f.d.v f.vt)
    (below : Below s.nextFrameId s.tbState.frames) (id free : Nat) (small : Fits f.payload) :
    ∃ z, Steps prog (f.remaining s id free) (f.summed z id free) ∧ Stable s z := by
  let ⟨u,first,prior⟩ := keyBytes key below id free
  let ⟨z,next,after⟩ := valBytes (value.keep prior.toPreserve) (Make.limitBelow prior below) id free
  exact ⟨z,first.thenDo (next.thenDo (f.addPair z id free small)),prior.trans after⟩

end Insert.Inspect
