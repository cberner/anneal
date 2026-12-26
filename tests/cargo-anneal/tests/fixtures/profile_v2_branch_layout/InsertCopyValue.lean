-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertKeepValue

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}

abbrev valueFrame (a : Plan) (d : Data) (xs : Slots) :=
  afterValueRange a a.valPos (idle 6 (slot (WriterArray.u32 a.endValue) ::
    idle 4 (blank :: (xs ++ at250 (views d 3)))))

abbrev valueWindow (a : Plan) (d : Data) (xs : Slots) :=
  valueFrame a d ([slot .unit, blank, blank, slot (view d.page)] ++
    xs ++ [blank, .dead])

abbrev valueLoan (t : Nat) := (savedTags 3).set 241 (tag t)

private theorem borrow (live : Running d (src a) page s x)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 109 8 (valueWindow a d (idle 6 [])) (valueLoan t)) :
    run post s x 109 2 (valueNarrow a d a.valPos .dead) (savedTags 2) := by
  let ⟨h, tip⟩ := live.resetPage
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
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
  valueWindow a d (blank :: slot (word a.valPos) :: idle 4 [])

private theorem low (fit : a.valPos < 2 ^ 64)
    (next : run post s x 109 11 (lower a d) (valueLoan t)) :
    run post s x 109 8 (valueWindow a d (idle 6 [])) (valueLoan t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

abbrev valueUpper (a : Plan) (d : Data) :=
  valueWindow a d
    (blank :: slot (word a.valPos) :: blank :: slot (word a.valPos) ::
      idle 2 [])

private theorem high (fit : a.valPos < 2 ^ 64)
    (next : run post s x 109 14 (valueUpper a d) (valueLoan t)) :
    run post s x 109 11 (lower a d) (valueLoan t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem borrowValue (h : Running d (src a) page s x)
    (fit : a.valPos < 2 ^ 64)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 109 14 (valueUpper a d) (valueLoan t)) :
    run post s x 109 2 (valueNarrow a d a.valPos .dead) (savedTags 2) :=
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
  valueWindow a d [blank, slot (word a.valPos), blank, slot (word a.valPos),
    slot (word a.val.length), .dead]

private abbrev reading (a : Plan) (d : Data) :=
  valueWindow a d
    [blank, slot (word a.valPos), blank, slot (word a.valPos), blank, blank]

private theorem activate
    (next : run post s x 109 16 (reading a d) (valueLoan t)) :
    run post s x 109 14 (valueUpper a d) (valueLoan t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private theorem length (h : Running d (src a) page s x)
    (owner : Owner x t) (small : a.val.length < 2 ^ 63)
    (next : ∀ y, Running d (src a) page s y → Owner y t →
      run post s y 110 1 (sized a d) (valueLoan t)) :
    run post s x 109 14 (valueUpper a d) (valueLoan t) := by
  refine activate ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafSlice.refDeref h.valid (.inr (valTag h))
      (LeafTypes.sliceRef (valSource h) small) rfl rfl rfl)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y ok more active
  have hy := h.extend ok more
  refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl) rfl rfl rfl
    (WriterSource.length ok (valSource h) small active _)
    (word_ok (Nat.lt_trans small (by decide))) (putLive rfl rfl) ?_
  intro z valid kept
  have hz := hy.extend valid kept
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := z) (next z hz ((owner.extend more).extend kept)) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private abbrev limits (a : Plan) (d : Data) :=
  valueWindow a d (blank :: slot (word a.valPos) ::
    slot (word (a.valPos + a.val.length)) :: idle 3 [])

private theorem addLength (hi : a.valPos + a.val.length < 2 ^ 64)
    (next : run post s x 111 3 (limits a d) (valueLoan t)) :
    run post s x 110 1 (sized a d) (valueLoan t) := by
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
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) rfl)))

abbrev valueIndex (a : Plan) (d : Data) :=
  valueWindow a d
    (withinRange a.valPos (a.valPos + a.val.length) :: idle 5 [])

private theorem pair (lo : a.valPos < 2 ^ 64)
    (hi : a.valPos + a.val.length < 2 ^ 64)
    (next : run post s x 111 6 (valueIndex a d) (valueLoan t)) :
    run post s x 111 3 (limits a d) (valueLoan t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))))

theorem selectValue (h : Running d (src a) page s x)
    (bound : a.valPos + a.val.length ≤ page.length)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 111 6 (valueIndex a d) (valueLoan t)) :
    run post s x 109 2 (valueNarrow a d a.valPos .dead) (savedTags 2) := by
  have small := Nat.lt_of_le_of_lt bound h.small
  have hi := Nat.lt_trans small (by decide : 9223372036854775808 < 2 ^ 64)
  have lo := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi
  refine borrowValue h lo ?_
  intro y t hy own
  have len := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) small
  exact length hy own len fun z hz oz =>
    addLength hi (pair lo hi (next z t hz oz))

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat}

abbrev valueSlice (a : Plan) := slot (part a.valPos a.val.length)

abbrev valueWrite (a : Plan) (d : Data) (xs : Slots) (arg : LocalSlot) :=
  valueFrame a d (xs ++ idle 5 [blank, arg])

private abbrev selected (a : Plan) (d : Data) :=
  valueWrite a d [slot .unit, blank, valueSlice a, blank, blank] .dead

abbrev valuePick (t : Nat) := (savedTags 3).set 240 (tag t)

private theorem index (h : Running d (src a) page s x) (owner : Owner x t)
    (bound : a.valPos + a.val.length ≤ page.length)
    (next : ∀ y u, Running d (src a) page s y → Owner y u →
      run post s y 112 0 (selected a d) (valuePick u)) :
    run post s x 111 6 (valueIndex a d) (valueLoan t) := by
  refine h.index (us := fun u =>
    (((valueLoan t).set 241 .none).set 242 .none).set 240 (tag u))
    owner bound rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (fun _ => putLive rfl rfl) ?_
  intro y u hy own _
  refine runEq (s := s) (x := y) (next y u hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev valuePlace (a : Plan) (d : Data) (arg : LocalSlot) :=
  valueWrite a d
    [slot .unit, valueSlice a, valueSlice a, .dead, .dead] arg

abbrev valueArgs (t u : Nat) := (valuePick t).set 239 (tag u)

private theorem destination (h : Running d (src a) page s x)
    (owner : Owner x t) (bound : a.valPos + a.val.length ≤ page.length)
    (next : ∀ y u, Running d (src a) page s y → Owner y u →
      run post s y 112 4 (valuePlace a d blank) (valueArgs t u)) :
    run post s x 112 0 (selected a d) (valuePick t) := by
  refine h.reborrow owner bound rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (putLive rfl rfl) ?_
  intro y hy own _
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := y) (next y x.next hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem placeValue (h : Running d (src a) page s x)
    (bound : a.valPos + a.val.length ≤ page.length)
    (next : ∀ y t u, Running d (src a) page s y → Owner y u →
      run post s y 112 4 (valuePlace a d blank) (valueArgs t u)) :
    run post s x 109 2 (valueNarrow a d a.valPos .dead) (savedTags 2) := by
  refine selectValue h bound ?_
  intro y t hy own
  exact index hy own bound fun z u hz oz =>
    destination hz oz bound fun w v hw ow => next w u v hw ow

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)
open LeafInput (arg)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat}

private abbrev written (a : Plan) (d : Data) :=
  valueWrite a d
    [slot .unit, blank, valueSlice a, .dead, .dead] blank

private abbrev argTags (t u v : Nat) := (valueArgs t u).set 249 (tag v)

private theorem fill (h : Running d (src a) page s x)
    (owner : Owner x u) (reader : (x.path 4).reader v)
    (bound : a.valPos + a.val.length ≤ page.length)
    (next : ∀ y, let p := LeafEdit.write page a.valPos a.val
      Running d (src a) p (update s p) y →
      run post (update s p) y 113 0 (written a d) (valuePick t)) :
    run post s x 112 5 (valuePlace a d (slot (arg 4 a.val)))
      (argTags t u v) := by
  refine h.copy owner (.inr reader) (valSource h) (by decide) bound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro y p live _
  refine runEq (s := (update s p)) (x := y) (next y live) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev wroteValue (a : Plan) (d : Data) :=
  afterValue a a.valPos (at250 (views d 3))

private theorem release
    (next : run post s x 113 4 (wroteValue a d) (savedTags 3)) :
    run post s x 113 0 (written a d) (valuePick t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem write (h : Running d (src a) page s x)
    (owner : Owner x u) (bound : a.valPos + a.val.length ≤ page.length)
    (next : ∀ y, let p := LeafEdit.write page a.valPos a.val
      Running d (src a) p (update s p) y →
      run post (update s p) y 113 4 (wroteValue a d) (savedTags 3)) :
    run post s x 112 4 (valuePlace a d blank) (valueArgs t u) := by
  have small := Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
    (Nat.lt_of_le_of_lt bound h.small)
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafSlice.refDeref h.valid (.inr (valTag h))
      (LeafTypes.sliceRef (valSource h) small) rfl rfl rfl)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y ok more active
  have hy := h.extend ok more
  have go := fill (post := post) (s := s) (t := t) hy (owner.extend more)
    active bound fun z hz => release (next z hz)
  refine runEq (s := s) (x := y) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem copyValue (h : Running d (src a) page s x)
    (small : a.endValue < 4294967296) (size : a.val.length ≤ a.endValue)
    (cap : a.endValue ≤ page.length)
    (next : ∀ y, let p := LeafEdit.write page a.valPos a.val
      Running d (src a) p (update s p) y →
      run post (update s p) y 113 4 (wroteValue a d) (savedTags 3)) :
    run post s x 105 4 (shiftedValue a d) (savedTags 2) := by
  have bound : a.valPos + a.val.length ≤ page.length :=
    Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel size)) cap
  exact keepValueEnd h small size fun y hy =>
    placeValue hy bound fun z t u hz own =>
      write (t := t) hz own bound next

end InsertTail
