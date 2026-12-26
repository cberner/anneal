-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsRoom

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (data)
variable {s : StateTb} {f : Inspect} {id : Nat} {p : PtrVal} {len : UInt64}
    {raw : Bytes} {t : TbTagVal}

abbrev pageLen (f : Inspect) (s : StateTb) (id : Nat) (v : Val) (t y : TbTagVal) :=
  outer.atPc s 2 14 2 (f.costs id unset unset (live v) (live v) dead dead dead)
    (f.costTags y t .none .none)

abbrev limit (f : Inspect) (s : StateTb) (id : Nat) (v : Val) (t : TbTagVal) (n : Nat) :=
  outer.atPc s 2 15 0 (f.costs id unset (word n) unset (live v) dead dead dead)
    (f.costTags .none t .none .none)

theorem pageLength (f : Inspect) (id : Nat) (view : View s (.slicePtr p len) t raw)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps prog (f.readPage s id (.slicePtr p len) t)
      (f.limit u id (.slicePtr p len) t raw.length) ∧ Stable s u := by
  let v := Val.slicePtr p len
  let temp := fun (u : StateTb) (y : TbTagVal) =>
    outer.atPc u 2 14 1 (f.costs id unset unset (live v) (live v) unset dead dead)
      (f.costTags y t .none .none)
  have lent : ∃ u y, Steps prog (f.readPage s id v t) (temp u y) ∧
      Stable s u ∧ Ref u bytes v y := by
    exact borrow (src := 32) (dst := 31)
      (ts' := fun y => f.costTags y t .none .none)
      view.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,y,step,keep,child⟩ := lent
  let st := f.pageLen u id v t y
  have eq : Stable u st := overlay _ _
  let prior := keep.trans eq
  let ⟨z,tested,after⟩ := bytesLen (child.keep eq.toPreserve) (Make.limitBelow prior below) 30
  have old : Steps prog (temp u y) st := Steps.one rfl
  let ⟨q,l,shape,plain⟩ := view.data
  cases shape
  rw [← plain.size]
  refine ⟨z,step.thenDo (old.thenDo (Steps.one ?_)),prior.trans after⟩
  have small : Fits len.toNat := u64_toNat_lt _
  rw [Removals.emitted small] at tested
  exact eval_core (s'' := z) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl tested (write_at small.valid rfl rfl rfl rfl)

theorem capacityBytes (h : PageRef s f.d f.pt p len raw)
    (below : Below s.nextFrameId s.tbState.frames) (id : Nat) (large : Prop) [Decidable large] :
    ∃ u t, Steps prog (f.more s id (if large then unset else dead))
      (f.limit u id (data p len) t raw.length) ∧ Stable s u := by
  have which : (if large then unset else dead) = dead ∨ (if large then unset else dead) = unset := by
    cases Decidable.em large with
    | inl yes => exact .inr (ite_eq_left yes)
    | inr no => exact .inl (ite_eq_right no)
  let ⟨u,t,step,keep,page⟩ := roomPage h below id
  let ⟨z,last,same⟩ := pageLength f id page (Make.limitBelow keep below)
  exact ⟨z,t,(f.roomStart s id _ which).thenDo (step.thenDo last),keep.trans same⟩

end Insert.Inspect
