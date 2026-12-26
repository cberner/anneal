-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsFinalFrame
public import InsTotal

@[expose] public section

namespace Insert.Tail

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s : StateTb} {e : Tail} {raw : Bytes} {n : Nat} {xs : List Entry}

theorem setup (e : Tail) (s : StateTb) : Steps prog (e.ready s) (e.request s) := by
  let mid := outer.atPc s 2 32 5 (e.ls Search.unit unset unset dead dead dead dead dead unset dead)
    e.clean
  refine Steps.thenDo (t := mid) ?_ ?_
  · exact Steps.move rfl (Steps.move rfl (Steps.one rfl))
  · exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem borrow (h : Inspect.Owner s e.id e.f.d.fmt raw n) :
    ∃ u t, Steps prog (e.ready s) (e.ask u t) ∧
      Stable s u ∧ Shared u leaf (Inspect.addr e.id) t := by
  let st := e.request s
  have eq : Stable s st := overlay _ _
  let here := h.grow (Grows.ofPreserve eq.toPreserve)
  let ls := e.ls Search.unit unset unset unset unset unset dead dead unset dead
  let ⟨u,t,run,keep,loan⟩ := here.borrow (ls := ls) e.clean rfl 58
  refine ⟨u,t,(e.setup s).thenDo (Steps.one ?_),eq.trans keep,loan⟩
  exact statement (body := body_2) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl run (write_local rfl rfl rfl rfl) rfl)

theorem occupied (h : Inspect.Owner s e.id e.f.d.fmt raw xs.length)
    (decoded : decodePage e.f.d.fmt raw = some (.leaf xs)) (fits : LeafFits e.f.d.fmt raw xs)
    (small : Fits raw.length) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ z, Steps prog (e.ready s) (e.seen z (Space.occupied e.f.d.fmt xs)) ∧ Stable s z := by
  let ⟨u,t,lent,keep,loan⟩ := borrow (e := e) h
  let st := e.ask u t
  have eq : Stable u st := overlay _ _
  let prior := keep.trans eq
  have ran : ∃ z, Steps prog st (e.seen z (Space.occupied e.f.d.fmt xs)) ∧ Stable st z := by
    exact (h.grow (Grows.ofPreserve prior.toPreserve)).total
      (b := 32) (i := 9) (dst := 57) (target := 33)
      (ls := e.ls Search.unit unset unset unset unset unset dead dead unset dead) (ts := e.clean)
      decoded fits small (Make.limitBelow prior below) (loan.keep eq.toPreserve)
      rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨z,total,after⟩ := ran
  exact ⟨z,lent.thenDo total,prior.trans after⟩

end Insert.Tail
