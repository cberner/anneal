-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsNewFrame
public import LeafSlice

@[expose] public section

namespace Insert.Make

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s : StateTb} {a : Make} {t : TbTagVal} {raw : Bytes}

abbrev indexed (a : Make) (s : StateTb) (v : Val) (t : TbTagVal) :=
  a.k.atPc s leafConstructorId 7 0
    (a.slots unset unset unset unset unset unset (live v) unset unset dead dead dead dead)
    (a.tags .none .none t .none .none .none .none)

abbrev paired (a : Make) (s : StateTb) (v : Val) (b t : TbTagVal) :=
  a.k.atPc s leafConstructorId 7 1
    (a.slots unset unset unset unset unset (live v) (live v) unset unset dead dead dead dead)
    (a.tags .none b t .none .none .none .none)

abbrev toArray (a : Make) (s : StateTb) (v : Val) (b t : TbTagVal) :=
  a.k.atPc s leafConstructorId 7 3
    (a.slots unset unset unset unset unset (live v) (live v) dead dead dead dead dead dead)
    (a.tags .none b t .none .none .none .none)

abbrev pairBytes (raw : Bytes) := (raw.drop 2).take 2

theorem limitBelow {u : StateTb} (h : Stable s u)
    (below : Below s.nextFrameId s.tbState.frames) :
    Below u.nextFrameId u.tbState.frames := by
  rw [h.frames]
  exact fun f hf => Nat.lt_of_lt_of_le (below f hf) h.next

theorem index (page : View s a.page t raw)
    (below : Below s.nextFrameId s.tbState.frames) (limit : LimitedAt s.mem a.p)
    (bound : 4 ≤ raw.length) :
    ∃ u v y, Steps prog (a.lent s t) (a.indexed u v y) ∧ Stable s u ∧
      View u v y (pairBytes raw) := by
  have ready : Stable s (a.lent s t) := overlay _ _
  let ⟨u,v,y,step,keep,window⟩ := index_at (p := a.p) (len := a.len)
    (page.keep ready.toPreserve) below limit (show 2 ≤ 4 by decide) bound 33
  refine ⟨u,v,y,Steps.one ?_,ready.trans keep,window⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    step (write_at window.check rfl rfl rfl rfl)

theorem prepare (page : View s a.page a.loan raw)
    (below : Below s.nextFrameId s.tbState.frames) (limit : LimitedAt s.mem a.p)
    (bound : 4 ≤ raw.length) :
    ∃ u v b t, Steps prog (a.initial s) (a.toArray u v b t) ∧ Stable s u ∧
      View u v b (pairBytes raw) := by
  let ⟨u,t,first,pres,lentView⟩ := lend page
  let ⟨w,v,y,mid,keep,window⟩ := index (a := a) lentView (limitBelow pres below)
    (by rw [pres.mem]; exact limit) bound
  have reborrow : ∃ z b, Steps prog (a.indexed w v y) (a.paired z v b y) ∧
      Stable w z ∧ Ref z bytes v b := by
    exact borrow (src := 33) (dst := 32)
      (ts' := fun b => a.tags .none b y .none .none .none .none)
      window.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨z,b,again,last,child⟩ := reborrow
  have done : Steps prog (a.paired z v b y) (a.toArray z v b y) :=
    Steps.move rfl (Steps.one rfl)
  exact ⟨z,v,b,y,first.thenDo (mid.thenDo (again.thenDo done)),pres.trans (keep.trans last),
    window.retag last.mem child.live⟩

end Insert.Make
