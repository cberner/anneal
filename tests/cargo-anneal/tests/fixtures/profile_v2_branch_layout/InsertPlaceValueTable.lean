-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertSkipValueTable
import EditWidth

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

abbrev valueTableArm (a : Plan) (n : Nat) (rest : Slots) :=
  afterValCell a n (idle 40 rest)

private abbrev block (a : Plan) (d : Data) (cond ref : LocalSlot) :=
  valueTableArm a a.valTarget (slot .unit :: cond :: ref :: .dead ::
    (temp343 (at365 (views d 6))))

private theorem activate
    (next : run post s x 141 7 (block a d blank blank) (savedTags 6)) :
    run post s x 141 4 (shiftedValueTable a d) (savedTags 6) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private abbrev tested (a : Plan) (d : Data) (b : Bool) :=
  block a d (slot (.bool b)) blank

private theorem test (live : Running d (src a) page s x)
    (next : ∀ y, Running d (src a) page s y →
      run post s y 142 0 (tested a d d.vw.isNone) (savedTags 6)) :
    run post s x 141 7 (block a d blank blank) (savedTags 6) := by
  let ⟨h, tip⟩ := live.resetPage
  refine WriterSteps.read (x := x.trim 1 2) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (EditWidth.borrow (mode := .mut) h.ready (h.live tip) .value
      rfl rfl rfl) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y valid grows reader
  refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl) rfl rfl rfl
    (EditWidth.isNone h.ready valid .value reader _) rfl (putLive rfl rfl) ?_
  intro z ok called
  have hz := h.extend ok (grows.trans called)
  refine runEq (s := s) (x := z) (next z hz) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev valueTableBranch (a : Plan) (d : Data) :=
  block a d blank .dead

private theorem taken {b : Bool}
    (next : run post s x (if b then 143 else 151) 1 (valueTableBranch a d) (savedTags 6)) :
    run post s x 142 0 (tested a d b) (savedTags 6) := by
  refine TbTrace.testFlag rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  cases b
  · refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
    refine runEq (s := s) (x := x) next ?_ ?_
    · apply grid <;> rfl
    · exact skipNone (by rfl) rfl
  · refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
    refine runEq (s := s) (x := x) next ?_ ?_
    · apply grid <;> rfl
    · exact skipNone (by rfl) rfl

theorem testValueTable (h : Running d (src a) page s x)
    (yes : ∀ y, Running d (src a) page s y → d.vw.isNone = true →
      run post s y 143 1 (valueTableBranch a d) (savedTags 6))
    (no : ∀ y, Running d (src a) page s y → d.vw.isNone = false →
      run post s y 151 1 (valueTableBranch a d) (savedTags 6)) :
    run post s x 141 4 (shiftedValueTable a d) (savedTags 6) := by
  refine activate (test h ?_)
  intro y hy
  refine taken ?_
  cases choice : d.vw.isNone
  · exact no y hy choice
  · exact yes y hy choice

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

abbrev temp359 (rest : Slots) :=
  idle 4 (blank :: blank :: rest)

abbrev valueTableNarrow (a : Plan) (d : Data) (j : Nat) (size : LocalSlot) :=
  valueTableArm a j (slot .unit :: blank :: .dead :: size ::
    temp343 (at365 (views d 6)))

private theorem size
    (next : run post s x 144 0
      (valueTableNarrow a d a.valTarget (slot (word 4))) (savedTags 6)) :
    run post s x 143 1 (valueTableBranch a d) (savedTags 6) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (putLive rfl rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem reserveValueTable (enough : 4 ≤ a.valTarget) (hi : a.valTarget < 2 ^ 64)
    (next : run post s x 145 2 (valueTableNarrow a d (a.valTarget - 4) .dead) (savedTags 6)) :
    run post s x 143 1 (valueTableBranch a d) (savedTags 6) := by
  have fit := Nat.lt_of_le_of_lt (Nat.sub_le a.valTarget 4) hi
  have four : 4 < 2 ^ 64 := by decide
  refine size ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub hi four enough))
    (pair_ok fit) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}

abbrev valueTableFrame (a : Plan) (d : Data) (xs : Slots) :=
  afterValCell a (a.valTarget - 4) (idle 40 (slot .unit :: blank :: .dead :: .dead ::
    blank :: (xs ++ (blank :: idle 5 (temp359 (at365 (views d 7)))))))

abbrev valueTableWindow (a : Plan) (d : Data) (xs : Slots) :=
  valueTableFrame a d ([slot .unit, blank, blank, slot (view d.page)] ++
    xs)

abbrev valueTableLoan (t : Nat) := (savedTags 7).set 347 (tag t)

private abbrev storage (a : Plan) (d : Data) :=
  valueTableArm a (a.valTarget - 4) (slot .unit :: blank :: .dead :: .dead ::
    blank :: slot .unit :: blank :: blank :: blank ::
      idle 5 (blank :: idle 5 (temp359 (at365 (views d 6)))))

private theorem allocateSlots
    (next : run post s x 145 6 (storage a d) (savedTags 6)) :
    run post s x 145 2 (valueTableNarrow a d (a.valTarget - 4) .dead) (savedTags 6) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private theorem borrow (live : Running d (src a) page s x)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 145 8 (valueTableWindow a d (idle 5 [])) (valueTableLoan t)) :
    run post s x 145 2 (valueTableNarrow a d (a.valTarget - 4) .dead) (savedTags 6) := by
  let ⟨h, tip⟩ := live.resetPage
  refine allocateSlots ?_
  have pageRef := EditSlice.pageRef h.ready h.backing h.length
  refine EditSlice.copy (mode := .mut) h.ready (h.live tip) pageRef
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (putLive rfl rfl) ?_
  intro y valid grows
  have hy := h.extend valid grows
  refine hy.reborrow (k := 0) (n := d.page.length) hy.owner
    (Nat.le_of_eq ((Nat.zero_add _).trans h.length.symm))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (putLive rfl rfl) ?_
  intro z hz full unchanged
  refine runEq (s := s) (x := z) (next z y.next hz full) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private abbrev lower (a : Plan) (d : Data) :=
  valueTableWindow a d (blank :: slot (word (a.valTarget - 4)) :: idle 3 [])

private theorem low (fit : (a.valTarget - 4) < 2 ^ 64)
    (next : run post s x 145 11 (lower a d) (valueTableLoan t)) :
    run post s x 145 8 (valueTableWindow a d (idle 5 [])) (valueTableLoan t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

abbrev valueTableUpper (a : Plan) (d : Data) :=
  valueTableWindow a d
    (blank :: slot (word (a.valTarget - 4)) :: blank :: slot (word (a.valTarget - 4)) ::
      idle 1 [])

private theorem high (fit : (a.valTarget - 4) < 2 ^ 64)
    (next : run post s x 145 14 (valueTableUpper a d) (valueTableLoan t)) :
    run post s x 145 11 (lower a d) (valueTableLoan t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem borrowValueTable (h : Running d (src a) page s x)
    (fit : (a.valTarget - 4) < 2 ^ 64)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 145 14 (valueTableUpper a d) (valueTableLoan t)) :
    run post s x 145 2 (valueTableNarrow a d (a.valTarget - 4) .dead) (savedTags 6) :=
  borrow h fun y t hy own => low fit (high fit (next y t hy own))

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}

private abbrev sized (a : Plan) (d : Data) :=
  valueTableWindow a d [blank, slot (word (a.valTarget - 4)), blank, slot (word (a.valTarget - 4)),
    slot (word 4)]

private theorem length
    (next : run post s x 146 0 (sized a d) (valueTableLoan t)) :
    run post s x 145 14 (valueTableUpper a d) (valueTableLoan t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (putLive rfl rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev limits (a : Plan) (d : Data) :=
  valueTableWindow a d (blank :: slot (word (a.valTarget - 4)) ::
    slot (word ((a.valTarget - 4) + 4)) :: idle 2 [])

private abbrev upper (a : Plan) (d : Data) :=
  valueTableWindow a d [blank, slot (word (a.valTarget - 4)),
    slot (word ((a.valTarget - 4) + 4)), slot (word (a.valTarget - 4)), slot (word 4)]

private theorem clear
    (next : run post s x 147 3 (limits a d) (valueTableLoan t)) :
    run post s x 147 1 (upper a d) (valueTableLoan t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem addLength (hi : (a.valTarget - 4) + 4 < 2 ^ 64)
    (next : run post s x 147 3 (limits a d) (valueTableLoan t)) :
    run post s x 146 0 (sized a d) (valueTableLoan t) := by
  have lo := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi
  have len := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hi
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add lo len hi))
    (pair_ok hi) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok hi)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) (clear next) ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

abbrev valueTableIndex (a : Plan) (d : Data) :=
  valueTableWindow a d
    (withinRange (a.valTarget - 4) ((a.valTarget - 4) + 4) :: idle 4 [])

private theorem pair (lo : (a.valTarget - 4) < 2 ^ 64)
    (hi : (a.valTarget - 4) + 4 < 2 ^ 64)
    (next : run post s x 147 6 (valueTableIndex a d) (valueTableLoan t)) :
    run post s x 147 3 (limits a d) (valueTableLoan t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))))

theorem selectValueTable (h : Running d (src a) page s x)
    (bound : (a.valTarget - 4) + 4 ≤ page.length)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 147 6 (valueTableIndex a d) (valueTableLoan t)) :
    run post s x 145 2 (valueTableNarrow a d (a.valTarget - 4) .dead) (savedTags 6) := by
  have small := Nat.lt_of_le_of_lt bound h.small
  have hi := Nat.lt_trans small (by decide : 9223372036854775808 < 2 ^ 64)
  have lo := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi
  refine borrowValueTable h lo ?_
  intro y t hy own
  exact length (addLength hi (pair lo hi (next y t hy own)))

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat}

abbrev valueTableSlice (a : Plan) := slot (part (a.valTarget - 4) 4)

abbrev valueTableWrite (a : Plan) (d : Data) (xs : Slots) :=
  valueTableFrame a d (xs ++ idle 4 [])

private abbrev selected (a : Plan) (d : Data) :=
  valueTableWrite a d [slot .unit, blank, valueTableSlice a, blank, blank]

abbrev valueTablePick (t : Nat) := (savedTags 7).set 346 (tag t)

private theorem index (h : Running d (src a) page s x) (owner : Owner x t)
    (bound : (a.valTarget - 4) + 4 ≤ page.length)
    (next : ∀ y u, Running d (src a) page s y → Owner y u →
      run post s y 148 0 (selected a d) (valueTablePick u)) :
    run post s x 147 6 (valueTableIndex a d) (valueTableLoan t) := by
  refine h.index (us := fun u =>
    (((valueTableLoan t).set 347 .none).set 348 .none).set 346 (tag u))
    owner bound rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (fun _ => putLive rfl rfl) ?_
  intro y u hy own _
  refine runEq (s := s) (x := y) (next y u hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev valueTablePlace (a : Plan) (d : Data) :=
  valueTableWrite a d
    [slot .unit, valueTableSlice a, valueTableSlice a, .dead, .dead]

abbrev valueTableArgs (t u : Nat) := (valueTablePick t).set 345 (tag u)

private theorem destination (h : Running d (src a) page s x)
    (owner : Owner x t) (bound : (a.valTarget - 4) + 4 ≤ page.length)
    (next : ∀ y u, Running d (src a) page s y → Owner y u →
      run post s y 148 3 (valueTablePlace a d) (valueTableArgs t u)) :
    run post s x 148 0 (selected a d) (valueTablePick t) := by
  refine h.reborrow owner bound rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (putLive rfl rfl) ?_
  intro y hy own _
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := y) (next y x.next hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem placeValueTable (h : Running d (src a) page s x)
    (bound : (a.valTarget - 4) + 4 ≤ page.length)
    (next : ∀ y t u, Running d (src a) page s y → Owner y u →
      run post s y 148 3 (valueTablePlace a d) (valueTableArgs t u)) :
    run post s x 145 2 (valueTableNarrow a d (a.valTarget - 4) .dead) (savedTags 6) := by
  refine selectValueTable h bound ?_
  intro y t hy own
  exact index hy own bound fun z u hz oz =>
    destination hz oz bound fun w v hw ow => next w u v hw ow

end InsertTail
