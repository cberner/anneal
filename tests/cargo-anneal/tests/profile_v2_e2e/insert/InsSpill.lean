-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsOwner

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec

variable {s : StateTb} {f : Inspect} {n tag : Nat} {p : PtrVal} {len : UInt64} {raw : Bytes}

abbrev capacitySlots (f : Inspect) (a lhs rhs loan bound : LocalSlot) :=
  f.first unset a ++ List.replicate 5 dead ++ [Search.unit,lhs,rhs,loan,bound,unset] ++
    List.replicate 9 dead ++ [unset] ++ tail29

abbrev capacityTags (f : Inspect) (a loan : TbTagVal) :=
  f.entryTags a ++ List.replicate 8 .none ++ [loan] ++ List.replicate 49 .none

abbrev promoted (f : Inspect) (s : StateTb) (id : Nat) (t : TbTagVal) :=
  outer.atPc s 2 2 9 (f.capacitySlots (slot id) unset unset (live (addr id)) dead)
    (f.capacityTags .none t)

abbrev saved (f : Inspect) (s : StateTb) (v : Val) (t : TbTagVal) (n : Nat) :=
  outer.atPc s 2 2 8 (f.capacitySlots (live (f.contents v n)) unset unset unset dead)
    (f.capacityTags (f.resultTag t) .none)

theorem discard (f : Inspect) (s : StateTb) (v : Val) (t y : TbTagVal) (n : Nat) :
    Steps prog (f.acquired s v t y n) (f.saved s v y n) := by
  let st := outer.atPc s 2 2 4 (f.opening (live (f.contents v n)) dead dead dead dead dead)
    (f.tags (f.resultTag y) .none .none .none .none .none)
  refine Steps.thenDo (t := st) ?_ ?_
  · exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))
  · let ls := f.first unset (live (f.contents v n)) ++ List.replicate 5 dead ++
      [Search.unit,unset,dead,dead,dead,unset] ++ List.replicate 9 dead ++ [unset] ++ tail29
    let temp := outer.atPc s 2 2 6 ls (f.capacityTags (f.resultTag y) .none)
    exact Steps.move rfl (Steps.move (t := temp) rfl (Steps.move rfl (Steps.one rfl)))

theorem spill (fresh : Fresh s.mem) (ok : WidthsOk f.d.fmt)
    (key : ∀ w, f.d.fmt.keyWidth = some w → Fits w) (cap : n ≤ 65535)
    (page : View s (.slicePtr p len) (.ptrTag (some tag)) raw)
    (loc : Codec.Located p) (limit : LimitedAt s.mem p) :
    ∃ u t, Steps prog (f.saved s (.slicePtr p len) (.ptrTag (some tag)) n)
        (f.promoted u s.mem.nextAllocId t) ∧
      Stable (f.save s p len n tag) u ∧ Owner u s.mem.nextAllocId f.d.fmt raw n ∧
      Shared u leaf (addr s.mem.nextAllocId) t := by
  let y := TbTagVal.ptrTag (some tag)
  let v := Val.slicePtr p len
  let id := s.mem.nextAllocId
  let st := f.saved s v y n
  let ls := f.capacitySlots (live (f.contents v n)) unset unset unset dead
  let ts := f.capacityTags (f.resultTag y) .none
  let ls' := f.capacitySlots (slot id) unset unset unset dead
  let base := f.save st p len n tag
  have same : Stable (f.save s p len n tag) base := overlay _ _
  have image := spillImage fresh ok key cap page loc limit
  have view : View (f.save s p len n tag) v (pageTag (f.save s p len n tag) id 0) raw := by
    rw [f.spillTag s p len n tag]
    exact page.grow (f.spillGrow p len n tag fresh)
  have own : Owner (f.save s p len n tag) id f.d.fmt raw n :=
    ⟨⟨p,len,image,view,loc⟩,⟨s.nextTag,f.spillRoot p len n tag fresh⟩⟩
  have fit : Fits n := Nat.lt_of_le_of_lt cap (by decide)
  have placed : promoteLocalToMemoryTb body_2.locals ls ts st 7 =
      .ok (leaf,⟨id,0⟩,ls',f.clean,base) :=
    Promotion.promote (s := st) (unused fresh) (lay := Codec.layout) rfl
      (Codec.encode ok fit page.check) (Codec.size _ _ _ _) (Nat.zero_lt_succ 55)
      rfl rfl rfl rfl rfl
  let ⟨u,t,run,keep,ref⟩ := (own.grow (Grows.ofPreserve same.toPreserve)).loan placed 16
  let stable := same.trans keep
  refine ⟨u,t,Steps.one ?_,stable,own.grow (Grows.ofPreserve stable.toPreserve),ref⟩
  exact statement (body := body_2) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl run (write_local rfl rfl rfl rfl) rfl)

end Insert.Inspect
