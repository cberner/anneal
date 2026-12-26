-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsOrder

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Number (numTag)

abbrev refused (f : Inspect) (s : StateTb) (id : Nat) :=
  outer.atPc s 2 38 0 (f.post id (flag false) ++ List.replicate 9 dead ++ [unset] ++ tail29)
    f.clean

abbrev testedOrder (f : Inspect) (s : StateTb) (id pg : Nat) (yes : Bool) :=
  outer.atPc s 2 7 3 (f.orderSlots id (flag yes) unset (live (Number.value pg)) dead)
    (f.orderTags numTag .none)

abbrev boundary (f : Inspect) (s : StateTb) (id pg : Nat) (yes : Bool) :=
  outer.atPc s 2 (if yes then 8 else 12) 0
    (f.orderSlots id unset unset (live (Number.value pg)) dead) (f.orderTags numTag .none)

abbrev more (f : Inspect) (s : StateTb) (id : Nat) (cmp : LocalSlot) :=
  outer.atPc s 2 13 0 (f.post id ++ [Search.unit,unset,dead,dead,dead,cmp,dead,dead,dead,unset]
    ++ tail29) f.clean

theorem full (f : Inspect) (s : StateTb) (id : Nat) :
    Steps prog (f.afterMax s id true) (f.refused s id) := by
  let mid := outer.atPc s 2 5 3 (f.first (flag false) (slot id) ++ List.replicate 5 dead ++
    [Search.unit,unset,dead,dead,dead,unset] ++ List.replicate 9 dead ++ [unset] ++ tail29) f.clean
  exact Steps.move rfl (Steps.move rfl (Steps.move (t := mid) rfl
    (Steps.move rfl (Steps.move rfl (Steps.one rfl)))))

theorem orderTest (f : Inspect) (s : StateTb) (id pg : Nat) (order : pageOrder pg ≤ 20) :
    Steps prog (f.received s id pg) (f.boundary s id pg (decide (0 < pageOrder pg))) := by
  let page := live (Number.value pg)
  let ts := f.orderTags numTag .none
  let x := integer .i8 (pageOrder pg)
  let start := outer.atPc s 2 7 1 (f.orderSlots id unset unset page dead) ts
  let next := outer.atPc s 2 7 2 (f.orderSlots id unset (live x) page dead) ts
  have a : Fits (pageOrder pg) := Nat.lt_of_le_of_lt order (by decide)
  have cmp : evalBinOp .gt x (integer .i8 0) = .ok (.bool (decide (0 < pageOrder pg))) :=
    greater a (Nat.zero_lt_succ _) (Nat.lt_of_le_of_lt order (by decide)) (Nat.zero_lt_succ _)
  have branch : ∀ yes, Steps prog (f.testedOrder s id pg yes) (f.boundary s id pg yes) := by
    intro yes
    cases yes <;> exact Steps.one rfl
  refine Steps.move (t := start) rfl (Steps.move (t := next) ?_ (Steps.move ?_ (branch _)))
  · exact assignAt rfl rfl rfl rfl rfl rfl rfl (Number.order_valid order) rfl rfl rfl rfl
  · exact assignAt rfl rfl rfl rfl rfl rfl
      (Insert.compare (.inr (.inl rfl)) rfl rfl cmp) rfl rfl rfl rfl rfl

theorem onePage (f : Inspect) (s : StateTb) (id pg : Nat) :
    Steps prog (f.boundary s id pg false) (f.more s id dead) :=
  Steps.move rfl (Steps.move rfl (Steps.one rfl))

end Insert.Inspect
