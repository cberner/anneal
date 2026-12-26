-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsRetag
public import InsReturn

@[expose] public section

namespace Insert.Make

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s z : StateTb} {raw : Bytes} {n : Nat} {t : TbTagVal}

/-- The local in the caller contains a fresh reborrow of the data,
even though LeafAccessor::new returns the accessor by value. -/
theorem popNew {caller : Link} {ls ls' : List LocalSlot}
    {ts : List TbTagVal} {ts' : TbTagVal → List TbTagVal}
    (a : Make)
    (page : View z a.page t raw) (ok : WidthsOk a.fmt) (fit : Fits n)
    (prior : Preserve s z) (top : Top z s.nextFrameId s.tbState.frames)
    (dest : ∀ u, resolvePlaceDestTb body_2.locals ls ts u (localPlace 7) leaf = .ok (imm 7,u))
    (empty : get ls 7 = some unset)
    (store : set ls 7 (live (a.value n)) = some ls')
    (tags : ∀ y, set ts 7 (a.resultTag y) = some (ts' y))
    (ret : let st := a.finished z n t
      evalStepTbWithState prog {} 0 st =
        retLeaf st s.nextFrameId (a.finalSlots n) caller 2 2 7 body_2.locals ls ts
          (a.value n) (a.resultTag t)) :
    ∃ u y, Steps prog (a.finished z n t) (caller.atPc u 2 2 0 ls' (ts' y)) ∧
      Stable s u ∧ View u a.page y raw := by
  let st := a.finished z n t
  have eq : Stable z st := overlay _ _
  let ⟨u,exitOk,stable,pres⟩ := restore (eq.top top) (slots := a.finalSlots n)
    (fun _ => rfl) (prior.trans eq.toPreserve) rfl
  have view := page.keep (eq.toPreserve.trans pres)
  let ⟨refs,disjoint,valid⟩ := validResult (a := a) view n
  let ⟨v,y,step,keep,shared⟩ := view.live.share
  have reborrow := resultShare a n step
  have write := write_at (a.valid view.check ok fit) (dest v) empty store (tags y)
  refine ⟨v,y,Steps.one ?_,stable.trans keep,view.retag keep.mem shared⟩
  unfold evalStepTbWith
  dsimp only at ret
  rw [ret]
  unfold retLeaf
  rw [exitOk]
  dsimp only
  rw [refs,disjoint,valid,reborrow]
  dsimp only
  rw [write]
  rfl

end Insert.Make
