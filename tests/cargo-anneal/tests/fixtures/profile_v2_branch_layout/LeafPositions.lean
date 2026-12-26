-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafLocals
import LeafKeyEnd
import LeafValueEnd

namespace LeafPositions
open Trusted.MirAst Trusted.MirSemantics TbTrace
open Spec (Entry keyStart word)
open LeafContext LeafMir LeafState LeafPlan WriterHeap SharedArith
open LeafSlots (head checks dead blank)
open LeafLocals (table offset payload assertion trailing)
open LeafWidth (Field)
open WriterSlice (pick)

private abbrev from69 : Slots :=
  let rest := trailing (List.replicate 4 blank)
  .dead :: (table ++ (offset ++ (payload ++ (assertion .dead ++ rest))))

abbrev placed (a : Entry) (k v : Nat) :=
  LeafLocals.starts a k v from69

private abbrev locals (field : Field) (d : Data) (a : Entry)
    (dst test index : LocalSlot) : Slots :=
  let value := pick field (dead 3) [dst, test, index]
  let key := pick field [dst, test, index] [slot (word (k d)), .dead, .dead]
  let afterValue := dead 3 ++ (blank :: (dead 3 ++ (blank :: from69)))
  let afterKey := dead 4 ++ (blank :: (value ++ afterValue))
  head a ++ (checks ++ (checks ++ (key ++ afterKey)))

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap}

private theorem testIndex (field : Field) (h : Ready d s) (live : Live s x 5)
    (p : Attempt d a)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      run d a s y (pick field 12 18) 6
        (locals field d a blank (slot (.bool (decide (d.index = 0)))) blank)) :
    run d a s x (pick field 12 18) 1 (locals field d a .dead .dead .dead) := by
  cases field <;> (
    refine steps 3 rfl ?_
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafScalar.readWritten h live rfl rfl rfl)
      (word_ok p.index) rfl rfl ?_
    intro y valid grows _
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (SharedArith.eq (n := 0) p.index (by decide)))
      rfl rfl rfl ?_
    exact next y valid grows
  )

private theorem firstKey (h : Backing d s) (live : Live s x 5)
    (zero : d.index = 0)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      run d a s y 18 1 (locals .key d a (slot (word (k d))) .dead .dead)) :
    run d a s x 12 6 (locals .key d a blank (slot (.bool true)) blank) := by
  have key : k d = keyStart d.c d.count := by
    unfold k
    rw [zero]
    rfl
  rw [key] at next
  refine steps 3 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.reborrow h.toReady live rfl rfl rfl) rfl rfl rfl ?_
  intro y valid grows fresh
  refine LeafCall.invoke (LeafCall.accessible h) (live.extend valid grows)
    (.inr fresh) (LeafSection.run h.toReady)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z ok called
  exact steps 3 rfl (next z ok (grows.trans called))

private theorem firstValue (h : Backing d s) (live : Live s x 5)
    (p : Attempt d a) (zero : d.index = 0)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      run d a s y 25 1 (locals .value d a (slot (word (v d))) .dead .dead)) :
    run d a s x 18 6 (locals .value d a blank (slot (.bool true)) blank) := by
  have value : v d = keyStart d.c d.count + d.budget := by
    unfold v
    rw [zero]
    rfl
  rw [value] at next
  have limit : keyStart d.c d.count + d.budget < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt p.keyBudget h.stored.small) (by decide)
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  refine steps 4 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.reborrow h.toReady live rfl rfl rfl) rfl rfl rfl ?_
  intro y valid grows fresh
  refine LeafCall.invoke (LeafCall.accessible h) (live.extend valid grows)
    (.inr fresh) (LeafSection.run h.toReady)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z ok called
  have pastSection := grows.trans called
  refine steps 2 rfl ?_
  refine WriterSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.readBudget h.toReady (live.extend ok pastSection)
      rfl rfl rfl) (word_ok h.stored.budget) rfl rfl ?_
  intro w vw read _
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start h.stored.budget limit))
    (pair_ok limit) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok limit) rfl rfl ?_
  exact steps 4 rfl (next w vw (pastSection.trans read))

private theorem previous (field : Field) (h : Backing d s) (live : Live s x 5)
    (p : Attempt d a) (pos : 0 < d.index)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      run d a s y (pick field 18 25) 1
        (locals field d a (slot (word (pick field (k d) (v d)))) .dead .dead)) :
    run d a s x (pick field 12 18) 6
      (locals field d a blank (slot (.bool false)) blank) := by
  have prior := Nat.sub_lt pos (by decide : 0 < 1)
  have fits := Nat.lt_trans prior p.index
  have cursor (col : LeafBuild.Column) :
      col.cursor d.page d.index = col.endAt d.page (d.index - 1) := by
    cases idx : d.index with
    | zero =>
      rw [idx] at pos
      exact False.elim (Nat.lt_irrefl _ pos)
    | succ i => rfl
  have call : LeafCall.Call s (pick field 4 5) (pick field body_4 body_5)
      (some (d.index - 1)) (word (pick field (k d) (v d))) .none := by
    cases field with
    | key =>
      have cert := LeafKeyEnd.run h (p.keyEnd _ prior)
      rw [← cursor] at cert
      exact cert
    | value =>
      have cert := LeafValueEnd.run h (p.valueEnd _ prior)
      rw [← cursor] at cert
      exact cert
  cases field <;> (
    refine steps 3 rfl ?_
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafScalar.reborrow h.toReady live rfl rfl rfl) rfl rfl rfl ?_
    intro y vy borrow fresh
    refine steps 2 rfl ?_
    refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafScalar.readWritten h.toReady (live.extend vy borrow)
        rfl rfl rfl) (word_ok p.index) rfl rfl ?_
    intro z vz read _
    have toCall := borrow.trans read
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (sub (n := 1) p.index (by decide) pos))
      (pair_ok fits) rfl rfl ?_
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok fits) rfl rfl ?_
    refine steps 1 rfl ?_
    refine LeafCall.invoke (LeafCall.accessible h) (live.extend vz toCall)
      (.inr (read.reader _ _ fresh)) call
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro w vw called
    exact steps 4 rfl (next w vw (toCall.trans called))
  )

private theorem column (field : Field) (h : Backing d s) (live : Live s x 5)
    (p : Attempt d a)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      run d a s y (pick field 18 25) 1
        (locals field d a (slot (word (pick field (k d) (v d)))) .dead .dead)) :
    run d a s x (pick field 12 18) 1 (locals field d a .dead .dead .dead) := by
  refine testIndex field h.toReady live p ?_
  intro y valid read
  have active := live.extend valid read
  have resume := fun z vz yz => next z vz (read.trans yz)
  cases check : decide (d.index = 0) with
  | false =>
    exact previous field h active p
      (Nat.pos_of_ne_zero (of_decide_eq_false check)) resume
  | true =>
    have zero := of_decide_eq_true check
    cases field with
    | key => exact firstKey h active zero resume
    | value => exact firstValue h active p zero resume

theorem place (h : Running d (some a) d.page s x) (tip : (x.path 1).tip = 2)
    (p : Attempt d a)
    (next : ∀ y, Running d (some a) d.page s y → (y.path 1).tip = 2 →
      run d a s y 25 1 (placed a (k d) (v d))) :
    run d a s x 12 1 (LeafSlots.initial a) := by
  have page : Backing d s := ⟨h.ready, h.backing⟩
  have live := h.live tip
  refine column .key page live p ?_
  intro y vy key
  refine column .value page (live.extend vy key) p ?_
  intro z vz value
  let ⟨ok, root⟩ := (h.extend vz (key.trans value)).resetPage
  exact next (z.trim 1 2) ok root

end LeafPositions
