-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertSkipKeyTable
import EditWidth

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

abbrev keyTableArm (a : Plan) (n : Nat) (rest : Slots) :=
  afterKeyCell a n (idle 34 rest)

private abbrev block (a : Plan) (d : Data) (cond ref : LocalSlot) :=
  keyTableArm a a.keyTarget (slot .unit :: cond :: ref :: .dead ::
    (blank :: temp421 (heldViews d 1)))

private theorem activate
    (next : run post s x 169 7 (block a d blank blank) (heldTags d 1)) :
    run post s x 169 4 (shiftedKeyTable a d) (heldTags d 1) := by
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
      run post s y 170 0 (tested a d d.kw.isNone) (heldTags d 1)) :
    run post s x 169 7 (block a d blank blank) (heldTags d 1) := by
  let ⟨h, tip⟩ := live.resetPage
  refine WriterSteps.read (x := x.trim 1 2) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (EditWidth.borrow (mode := .mut) h.ready (h.live tip) .key
      rfl rfl rfl) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y valid grows reader
  refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl) rfl rfl rfl
    (EditWidth.isNone h.ready valid .key reader _) rfl (putLive rfl rfl) ?_
  intro z ok called
  have hz := h.extend ok (grows.trans called)
  refine runEq (s := s) (x := z) (next z hz) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev keyTableBranch (a : Plan) (d : Data) :=
  block a d blank .dead

private theorem taken {b : Bool}
    (next : run post s x (if b then 171 else 179) 1 (keyTableBranch a d) (heldTags d 1)) :
    run post s x 170 0 (tested a d b) (heldTags d 1) := by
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

theorem testKeyTable (h : Running d (src a) page s x)
    (yes : ∀ y, Running d (src a) page s y → d.kw.isNone = true →
      run post s y 171 1 (keyTableBranch a d) (heldTags d 1))
    (no : ∀ y, Running d (src a) page s y → d.kw.isNone = false →
      run post s y 179 1 (keyTableBranch a d) (heldTags d 1)) :
    run post s x 169 4 (shiftedKeyTable a d) (heldTags d 1) := by
  refine activate (test h ?_)
  intro y hy
  refine taken ?_
  cases choice : d.kw.isNone
  · exact no y hy choice
  · exact yes y hy choice

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

abbrev keyTableNarrow (a : Plan) (d : Data) (j : Nat) (size : LocalSlot) :=
  keyTableArm a j (slot .unit :: blank :: .dead :: size ::
    (blank :: temp421 (heldViews d 1)))

private theorem size
    (next : run post s x 172 0
      (keyTableNarrow a d a.keyTarget (slot (word 4))) (heldTags d 1)) :
    run post s x 171 1 (keyTableBranch a d) (heldTags d 1) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (putLive rfl rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem reserveKeyTable (enough : 4 ≤ a.keyTarget) (hi : a.keyTarget < 2 ^ 64)
    (next : run post s x 173 2 (keyTableNarrow a d (a.keyTarget - 4) .dead) (heldTags d 1)) :
    run post s x 171 1 (keyTableBranch a d) (heldTags d 1) := by
  have fit := Nat.lt_of_le_of_lt (Nat.sub_le a.keyTarget 4) hi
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

abbrev keyTableFrame (a : Plan) (d : Data) (xs : Slots) :=
  afterKeyCell a (a.keyTarget - 4) (idle 34 (slot .unit :: blank :: .dead :: .dead ::
    blank :: (xs ++ (blank :: idle 33 (heldViews d 2)))))

abbrev keyTableWindow (a : Plan) (d : Data) (xs : Slots) :=
  keyTableFrame a d ([slot .unit, blank, blank, slot (view d.page)] ++
    xs)

abbrev keyTableLoan (d : Data) (t : Nat) := (heldTags d 2).set 424 (tag t)

private abbrev storage (a : Plan) (d : Data) :=
  keyTableArm a (a.keyTarget - 4) (slot .unit :: blank :: .dead :: .dead ::
    blank :: slot .unit :: blank :: blank :: blank ::
      idle 5 (blank :: idle 33 (heldViews d 1)))

private theorem allocateSlots
    (next : run post s x 173 6 (storage a d) (heldTags d 1)) :
    run post s x 173 2 (keyTableNarrow a d (a.keyTarget - 4) .dead) (heldTags d 1) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private theorem borrow (live : Running d (src a) page s x)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 173 8 (keyTableWindow a d (idle 5 [])) (keyTableLoan d t)) :
    run post s x 173 2 (keyTableNarrow a d (a.keyTarget - 4) .dead) (heldTags d 1) := by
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
  keyTableWindow a d (blank :: slot (word (a.keyTarget - 4)) :: idle 3 [])

private theorem low (fit : (a.keyTarget - 4) < 2 ^ 64)
    (next : run post s x 173 11 (lower a d) (keyTableLoan d t)) :
    run post s x 173 8 (keyTableWindow a d (idle 5 [])) (keyTableLoan d t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

abbrev keyTableUpper (a : Plan) (d : Data) :=
  keyTableWindow a d
    (blank :: slot (word (a.keyTarget - 4)) :: blank :: slot (word (a.keyTarget - 4)) ::
      idle 1 [])

private theorem high (fit : (a.keyTarget - 4) < 2 ^ 64)
    (next : run post s x 173 14 (keyTableUpper a d) (keyTableLoan d t)) :
    run post s x 173 11 (lower a d) (keyTableLoan d t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem borrowKeyTable (h : Running d (src a) page s x)
    (fit : (a.keyTarget - 4) < 2 ^ 64)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 173 14 (keyTableUpper a d) (keyTableLoan d t)) :
    run post s x 173 2 (keyTableNarrow a d (a.keyTarget - 4) .dead) (heldTags d 1) :=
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
  keyTableWindow a d [blank, slot (word (a.keyTarget - 4)), blank, slot (word (a.keyTarget - 4)),
    slot (word 4)]

private theorem length
    (next : run post s x 174 0 (sized a d) (keyTableLoan d t)) :
    run post s x 173 14 (keyTableUpper a d) (keyTableLoan d t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (putLive rfl rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev limits (a : Plan) (d : Data) :=
  keyTableWindow a d (blank :: slot (word (a.keyTarget - 4)) ::
    slot (word ((a.keyTarget - 4) + 4)) :: idle 2 [])

private abbrev upper (a : Plan) (d : Data) :=
  keyTableWindow a d [blank, slot (word (a.keyTarget - 4)),
    slot (word ((a.keyTarget - 4) + 4)), slot (word (a.keyTarget - 4)), slot (word 4)]

private theorem clear
    (next : run post s x 175 3 (limits a d) (keyTableLoan d t)) :
    run post s x 175 1 (upper a d) (keyTableLoan d t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem addLength (hi : (a.keyTarget - 4) + 4 < 2 ^ 64)
    (next : run post s x 175 3 (limits a d) (keyTableLoan d t)) :
    run post s x 174 0 (sized a d) (keyTableLoan d t) := by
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

abbrev keyTableIndex (a : Plan) (d : Data) :=
  keyTableWindow a d
    (withinRange (a.keyTarget - 4) ((a.keyTarget - 4) + 4) :: idle 4 [])

private abbrev paired (a : Plan) (d : Data) :=
  keyTableWindow a d
    [withinRange (a.keyTarget - 4) ((a.keyTarget - 4) + 4), blank, blank, .dead, .dead]

private theorem finishPair
    (next : run post s x 175 6 (keyTableIndex a d) (keyTableLoan d t)) :
    run post s x 175 4 (paired a d) (keyTableLoan d t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem pair (lo : (a.keyTarget - 4) < 2 ^ 64)
    (hi : (a.keyTarget - 4) + 4 < 2 ^ 64)
    (next : run post s x 175 6 (keyTableIndex a d) (keyTableLoan d t)) :
    run post s x 175 3 (limits a d) (keyTableLoan d t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) (finishPair next) ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

theorem selectKeyTable (h : Running d (src a) page s x)
    (bound : (a.keyTarget - 4) + 4 ≤ page.length)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 175 6 (keyTableIndex a d) (keyTableLoan d t)) :
    run post s x 173 2 (keyTableNarrow a d (a.keyTarget - 4) .dead) (heldTags d 1) := by
  have small := Nat.lt_of_le_of_lt bound h.small
  have hi := Nat.lt_trans small (by decide : 9223372036854775808 < 2 ^ 64)
  have lo := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi
  refine borrowKeyTable h lo ?_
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

abbrev keyTableSlice (a : Plan) := slot (part (a.keyTarget - 4) 4)

abbrev keyTableWrite (a : Plan) (d : Data) (xs : Slots) :=
  keyTableFrame a d (xs ++ idle 4 [])

private abbrev selected (a : Plan) (d : Data) :=
  keyTableWrite a d [slot .unit, blank, keyTableSlice a, blank, blank]

abbrev keyTablePick (d : Data) (t : Nat) := (heldTags d 2).set 423 (tag t)

private theorem index (h : Running d (src a) page s x) (owner : Owner x t)
    (bound : (a.keyTarget - 4) + 4 ≤ page.length)
    (next : ∀ y u, Running d (src a) page s y → Owner y u →
      run post s y 176 0 (selected a d) (keyTablePick d u)) :
    run post s x 175 6 (keyTableIndex a d) (keyTableLoan d t) := by
  refine h.index (us := fun u =>
    (((keyTableLoan d t).set 424 .none).set 425 .none).set 423 (tag u))
    owner bound rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (fun _ => putLive rfl rfl) ?_
  intro y u hy own _
  refine runEq (s := s) (x := y) (next y u hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev keyTablePlace (a : Plan) (d : Data) :=
  keyTableWrite a d
    [slot .unit, keyTableSlice a, keyTableSlice a, .dead, .dead]

abbrev keyTableArgs (d : Data) (t u : Nat) := (keyTablePick d t).set 422 (tag u)

private theorem destination (h : Running d (src a) page s x)
    (owner : Owner x t) (bound : (a.keyTarget - 4) + 4 ≤ page.length)
    (next : ∀ y u, Running d (src a) page s y → Owner y u →
      run post s y 176 3 (keyTablePlace a d) (keyTableArgs d t u)) :
    run post s x 176 0 (selected a d) (keyTablePick d t) := by
  refine h.reborrow owner bound rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (putLive rfl rfl) ?_
  intro y hy own _
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := y) (next y x.next hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem placeKeyTable (h : Running d (src a) page s x)
    (bound : (a.keyTarget - 4) + 4 ≤ page.length)
    (next : ∀ y t u, Running d (src a) page s y → Owner y u →
      run post s y 176 3 (keyTablePlace a d) (keyTableArgs d t u)) :
    run post s x 173 2 (keyTableNarrow a d (a.keyTarget - 4) .dead) (heldTags d 1) := by
  refine selectKeyTable h bound ?_
  intro y t hy own
  exact index hy own bound fun z u hz oz =>
    destination hz oz bound fun w v hw ow => next w u v hw ow

end InsertTail
