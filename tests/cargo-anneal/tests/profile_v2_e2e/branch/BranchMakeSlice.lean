-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchMakePage
public import LeafSlice

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

namespace Build

variable {a : Build} {s z : StateTb} {p : PtrVal} {len : UInt64} {raw xs : Bytes}
  {n : Nat} {v : Val} {t r : TbTagVal}

abbrev sliceSlots (a : Build) (input piece buf data page span : LocalSlot) :=
  a.slots unset unset unset unset unset input piece buf data page span dead dead dead

abbrev pairBytes (raw : Bytes) := (raw.drop 2).take 2

abbrev lent (a : Build) (s : StateTb) (v : Val) (t y : TbTagVal) :=
  a.k.atPc s 9 8 1
    (a.sliceSlots unset unset (live v) (live v) unset dead)
    (a.tags .none .none .none y t .none .none)

abbrev takeSlice (a : Build) (s : StateTb) (v : Val) (t y : TbTagVal) :=
  a.k.atPc s 9 8 4
    (a.sliceSlots unset unset (live v) (live v) dead (live (halfOpen 2 4)))
    (a.tags .none .none .none y t .none .none)

abbrev indexed (a : Build) (s : StateTb) (v : Val) (t : TbTagVal) (x : Val) (y : TbTagVal) :=
  a.k.atPc s 9 9 0 (a.sliceSlots unset (live x) unset (live v) dead unset)
    (a.tags .none .none y .none t .none .none)

abbrev paired (a : Build) (s : StateTb) (v : Val) (t : TbTagVal) (x : Val) (y b : TbTagVal) :=
  a.k.atPc s 9 9 1 (a.sliceSlots (live x) (live x) unset (live v) dead unset)
    (a.tags .none b y .none t .none .none)

abbrev toArray (a : Build) (s : StateTb) (v : Val) (t : TbTagVal) (x : Val) (y b : TbTagVal) :=
  a.k.atPc s 9 9 3 (a.sliceSlots (live x) (live x) dead (live v) dead dead)
    (a.tags .none b y .none t .none .none)

theorem sliceRange (a : Build) (page : View s v t raw) :
    ∃ u y, Steps a.prog (a.loaded s v t) (a.takeSlice u v t y) ∧
      Stable s u ∧ View u v y raw := by
  have loan : ∃ u y, Steps a.prog (a.loaded s v t) (a.lent u v t y) ∧
      Stable s u ∧ Ref u bytes v y := by
    exact borrow (src := 36) (dst := 35)
      (ts' := fun y => a.tags .none .none .none y t .none .none)
      page.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,y,first,prior,child⟩ := loan
  exact ⟨u,y,first.thenDo (Steps.move rfl (Steps.move rfl (Steps.one rfl))),
    prior,page.retag prior.mem child.live⟩

theorem getPair (a : Build) (view : View s (.slicePtr p len) t raw)
    (below : Below s.nextFrameId s.tbState.frames) (limit : LimitedAt s.mem p)
    (bound : 4 ≤ raw.length) :
    ∃ z x y b, Steps a.prog (a.loaded s (.slicePtr p len) t)
        (a.toArray z (.slicePtr p len) t x y b) ∧
      Stable s z ∧ View z x b (pairBytes raw) := by
  let v := Val.slicePtr p len
  let ⟨u,r,first,ku,page⟩ := a.sliceRange view
  have ready : Stable u (a.takeSlice u v t r) := overlay _ _
  have here := ku.trans ready
  let ⟨w,x,y,step,keep,window⟩ := index_at (p := p) (len := len)
    (page.keep ready.toPreserve) (limitBelow here below)
    (by rw [here.mem]; exact limit) (show 2 ≤ 4 by decide) bound 34
  have call : Steps a.prog (a.takeSlice u v t r) (a.indexed w v t x y) := by
    exact Steps.one (eval_core (s'' := w) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      step (write_at window.check rfl rfl rfl rfl))
  have reborrow : ∃ z b, Steps a.prog (a.indexed w v t x y) (a.paired z v t x y b) ∧
      Stable w z ∧ Ref z bytes x b := by
    exact borrow (src := 34) (dst := 33)
      (ts' := fun b => a.tags .none b y .none t .none .none)
      window.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨z,b,again,last,child⟩ := reborrow
  have done : Steps a.prog (a.paired z v t x y b) (a.toArray z v t x y b) :=
    Steps.move rfl (Steps.one rfl)
  exact ⟨z,x,y,b,first.thenDo (call.thenDo (again.thenDo done)),here.trans (keep.trans last),
    window.retag last.mem child.live⟩

end Build

end Branch
