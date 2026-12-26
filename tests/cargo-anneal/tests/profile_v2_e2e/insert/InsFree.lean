-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsTotal
public import InsSubtract

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s : StateTb} {f : Inspect} {id : Nat} {v : Val} {t : TbTagVal} {raw : Bytes}
    {xs : List Entry}

theorem lendFirst (access : Owner s id f.d.fmt raw xs.length) (v : Val) (t : TbTagVal) :
    ∃ u y, Steps prog (f.limit s id v t raw.length) (f.askUsed u id v t y raw.length) ∧
      Stable s u ∧ Shared u leaf (addr id) y := by
  let st := f.beforeUsed s id v t raw.length
  have eq : Stable s st := overlay _ _
  have init : Steps prog (f.limit s id v t raw.length) st :=
    Steps.move rfl (Steps.move rfl (Steps.one rfl))
  let here := access.grow (Grows.ofPreserve eq.toPreserve)
  let ls := f.need id v raw.length unset unset
  let ⟨u,y,run,keep,loan⟩ := here.borrow (ls := ls) (f.costTags .none t .none .none) rfl 35
  refine ⟨u,y,init.thenDo (Steps.one ?_),eq.trans keep,loan⟩
  exact statement (body := body_2) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl run (write_local rfl rfl rfl rfl) rfl)

theorem firstTotal (access : Owner s id f.d.fmt raw xs.length) (v : Val) (t : TbTagVal)
    (decoded : decodePage f.d.fmt raw = some (.leaf xs)) (fits : LeafFits f.d.fmt raw xs)
    (small : Fits raw.length) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ z, Steps prog (f.limit s id v t raw.length)
      (f.costed z id v t raw.length (Space.occupied f.d.fmt xs)) ∧ Stable s z := by
  let ⟨u,y,lent,keep,loan⟩ := lendFirst access v t
  let st := f.askUsed u id v t y raw.length
  have eq : Stable u st := overlay _ _
  let prior := keep.trans eq
  have ran : ∃ z, Steps prog st (f.costed z id v t raw.length (Space.occupied f.d.fmt xs)) ∧
      Stable st z := by
    exact (access.grow (Grows.ofPreserve prior.toPreserve)).total
      (b := 15) (i := 4) (dst := 34) (target := 16)
      (ls := f.need id v raw.length unset unset) (ts := f.costTags .none t .none .none)
      decoded fits small (Make.limitBelow prior below) (loan.keep eq.toPreserve)
      rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨z,total,after⟩ := ran
  exact ⟨z,lent.thenDo total,prior.trans after⟩

end Insert.Inspect
