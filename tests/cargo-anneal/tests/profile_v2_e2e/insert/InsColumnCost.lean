-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsColumn
public import RetPage

@[expose] public section

namespace Insert.Column

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


abbrev stage (c : Column) (s : StateTb) (a i block pc : Nat) (loan extra : LocalSlot) :=
  outer.atPc s 2 (c.pc block) pc
    (c.slots a (Inspect.slot i) [Search.unit,unset,loan,extra,unset]) (c.tags .none .none)

theorem done (c : Column) (s : StateTb) (a i : Nat) :
    Steps prog (c.stage s a i 6 0 dead dead) (c.after s a i) := by
  cases c with
  | mk _ _ _ p => cases p <;> exact Steps.move rfl (Steps.one rfl)

theorem fixed (c : Column) (s : StateTb) (a i : Nat) :
    Steps prog (c.check s a i false) (c.after s a i) := by
  refine Steps.thenDo ?_ (c.done s a i)
  let next := c.stage s a i 5 0 unset dead
  cases c with
  | mk _ _ _ p =>
    cases p <;> exact Steps.move (t := next) rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

theorem measure (c : Column) (s : StateTb) (a i : Nat) :
    Steps prog (c.check s a i true) (c.stage s a i 3 0 dead (Borrowed.word 4)) := by
  let next := c.stage s a i 2 0 unset dead
  cases c with
  | mk _ _ _ p =>
    cases p <;> exact Steps.move (t := next) rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

theorem increase (c : Column) (s : StateTb) (i : Nat) {a : Nat}
    (start : Fits a) (sum : Fits (a+4)) :
    Steps prog (c.stage s a i 3 0 dead (Borrowed.word 4))
      (c.stage s (a+4) i 4 1 dead (Borrowed.word 4)) := by
  have four : Fits 4 := by unfold Fits; decide
  let active := fun block pc pair => outer.atPc s 2 (c.pc block) pc
    (c.slots a (Inspect.slot i) [Search.unit,unset,dead,Borrowed.word 4,pair])
    (c.tags .none .none)
  refine Steps.move (t := active 3 1 (live (Removals.okVal (a+4)))) ?_ ?_
  · cases c with
    | mk _ _ _ p =>
      cases p <;> exact assignAt rfl rfl rfl rfl rfl rfl
        (Removals.checked (.inr rfl) rfl rfl (Fits.add start four sum)) sum.pair rfl rfl rfl rfl
  refine Steps.move (t := active 4 0 (.partialTuple [some (usize (a+4)),none])) ?_ ?_
  · cases c with
    | mk _ _ _ p => cases p <;> rfl
  cases c with
  | mk _ _ _ p =>
    cases p <;> exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl sum.valid rfl rfl rfl rfl)

theorem finish (c : Column) (s : StateTb) (a i : Nat) :
    Steps prog (c.stage s a i 4 1 dead (Borrowed.word 4)) (c.stage s a i 6 0 dead dead) := by
  cases c with
  | mk _ _ _ p => cases p <;> exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem cost (c : Column) (s : StateTb) (i : Nat) {a : Nat} (sum : Fits (a + c.fee)) :
    Steps prog (c.check s a i c.width.isNone) (c.after s (a + c.fee) i) := by
  have small : Fits a := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) sum
  unfold fee Space.lane at sum ⊢
  cases eq : c.width.isNone with
  | false => exact c.fixed s a i
  | true =>
    rw [eq] at sum
    exact (c.measure s a i).thenDo ((c.increase s i small sum).thenDo
      ((c.finish s (a+4) i).thenDo (c.done s (a+4) i)))

end Insert.Column
