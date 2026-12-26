-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertKeepKey

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}

abbrev keyFrame (a : Plan) (d : Data) (xs : Slots) :=
  afterKeyRange a a.keyPos (idle 6 (slot (WriterArray.u32 a.endKey) ::
    idle 4 (blank :: (xs ++ at281 (views d 5)))))

abbrev keyWindow (a : Plan) (d : Data) (xs : Slots) :=
  keyFrame a d ([slot .unit, blank, blank, slot (view d.page)] ++
    xs ++ [blank, .dead])

abbrev keyLoan (t : Nat) := (savedTags 5).set 272 (tag t)

private theorem borrow (live : Running d (src a) page s x)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 120 8 (keyWindow a d (idle 6 [])) (keyLoan t)) :
    run post s x 120 2 (keyNarrow a d a.keyPos .dead) (savedTags 4) := by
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
  keyWindow a d (blank :: slot (word a.keyPos) :: idle 4 [])

private theorem low (fit : a.keyPos < 2 ^ 64)
    (next : run post s x 120 11 (lower a d) (keyLoan t)) :
    run post s x 120 8 (keyWindow a d (idle 6 [])) (keyLoan t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

abbrev keyUpper (a : Plan) (d : Data) :=
  keyWindow a d
    (blank :: slot (word a.keyPos) :: blank :: slot (word a.keyPos) ::
      idle 2 [])

private theorem high (fit : a.keyPos < 2 ^ 64)
    (next : run post s x 120 14 (keyUpper a d) (keyLoan t)) :
    run post s x 120 11 (lower a d) (keyLoan t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem borrowKey (h : Running d (src a) page s x)
    (fit : a.keyPos < 2 ^ 64)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 120 14 (keyUpper a d) (keyLoan t)) :
    run post s x 120 2 (keyNarrow a d a.keyPos .dead) (savedTags 4) :=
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
  keyWindow a d [blank, slot (word a.keyPos), blank, slot (word a.keyPos),
    slot (word a.key.length), .dead]

private abbrev reading (a : Plan) (d : Data) :=
  keyWindow a d
    [blank, slot (word a.keyPos), blank, slot (word a.keyPos), blank, blank]

private theorem activate
    (next : run post s x 120 16 (reading a d) (keyLoan t)) :
    run post s x 120 14 (keyUpper a d) (keyLoan t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private theorem length (h : Running d (src a) page s x)
    (owner : Owner x t) (small : a.key.length < 2 ^ 63)
    (next : ∀ y, Running d (src a) page s y → Owner y t →
      run post s y 121 1 (sized a d) (keyLoan t)) :
    run post s x 120 14 (keyUpper a d) (keyLoan t) := by
  refine activate ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafSlice.refDeref h.valid (.inr (keyTag h))
      (LeafTypes.sliceRef (keySource h) small) rfl rfl rfl)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y ok more active
  have hy := h.extend ok more
  refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl) rfl rfl rfl
    (WriterSource.length ok (keySource h) small active _)
    (word_ok (Nat.lt_trans small (by decide))) (putLive rfl rfl) ?_
  intro z valid kept
  have hz := hy.extend valid kept
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := z) (next z hz ((owner.extend more).extend kept)) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private abbrev limits (a : Plan) (d : Data) :=
  keyWindow a d (blank :: slot (word a.keyPos) ::
    slot (word (a.keyPos + a.key.length)) :: idle 3 [])

private abbrev upper (a : Plan) (d : Data) :=
  keyWindow a d [blank, slot (word a.keyPos),
    slot (word (a.keyPos + a.key.length)), slot (word a.keyPos), slot (word a.key.length), .dead]

private theorem clear
    (next : run post s x 122 3 (limits a d) (keyLoan t)) :
    run post s x 122 1 (upper a d) (keyLoan t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem addLength (hi : a.keyPos + a.key.length < 2 ^ 64)
    (next : run post s x 122 3 (limits a d) (keyLoan t)) :
    run post s x 121 1 (sized a d) (keyLoan t) := by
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

abbrev keyIndex (a : Plan) (d : Data) :=
  keyWindow a d
    (withinRange a.keyPos (a.keyPos + a.key.length) :: idle 5 [])

private theorem pair (lo : a.keyPos < 2 ^ 64)
    (hi : a.keyPos + a.key.length < 2 ^ 64)
    (next : run post s x 122 6 (keyIndex a d) (keyLoan t)) :
    run post s x 122 3 (limits a d) (keyLoan t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))))

theorem selectKey (h : Running d (src a) page s x)
    (bound : a.keyPos + a.key.length ≤ page.length)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 122 6 (keyIndex a d) (keyLoan t)) :
    run post s x 120 2 (keyNarrow a d a.keyPos .dead) (savedTags 4) := by
  have small := Nat.lt_of_le_of_lt bound h.small
  have hi := Nat.lt_trans small (by decide : 9223372036854775808 < 2 ^ 64)
  have lo := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi
  refine borrowKey h lo ?_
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

abbrev keySlice (a : Plan) := slot (part a.keyPos a.key.length)

abbrev keyWrite (a : Plan) (d : Data) (xs : Slots) (arg : LocalSlot) :=
  keyFrame a d (xs ++ idle 5 [blank, arg])

private abbrev selected (a : Plan) (d : Data) :=
  keyWrite a d [slot .unit, blank, keySlice a, blank, blank] .dead

abbrev keyPick (t : Nat) := (savedTags 5).set 271 (tag t)

private theorem index (h : Running d (src a) page s x) (owner : Owner x t)
    (bound : a.keyPos + a.key.length ≤ page.length)
    (next : ∀ y u, Running d (src a) page s y → Owner y u →
      run post s y 123 0 (selected a d) (keyPick u)) :
    run post s x 122 6 (keyIndex a d) (keyLoan t) := by
  refine h.index (us := fun u =>
    (((keyLoan t).set 272 .none).set 273 .none).set 271 (tag u))
    owner bound rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (fun _ => putLive rfl rfl) ?_
  intro y u hy own _
  refine runEq (s := s) (x := y) (next y u hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev keyPlace (a : Plan) (d : Data) (arg : LocalSlot) :=
  keyWrite a d
    [slot .unit, keySlice a, keySlice a, .dead, .dead] arg

abbrev keyArgs (t u : Nat) := (keyPick t).set 270 (tag u)

private theorem destination (h : Running d (src a) page s x)
    (owner : Owner x t) (bound : a.keyPos + a.key.length ≤ page.length)
    (next : ∀ y u, Running d (src a) page s y → Owner y u →
      run post s y 123 4 (keyPlace a d blank) (keyArgs t u)) :
    run post s x 123 0 (selected a d) (keyPick t) := by
  refine h.reborrow owner bound rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (putLive rfl rfl) ?_
  intro y hy own _
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := y) (next y x.next hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem placeKey (h : Running d (src a) page s x)
    (bound : a.keyPos + a.key.length ≤ page.length)
    (next : ∀ y t u, Running d (src a) page s y → Owner y u →
      run post s y 123 4 (keyPlace a d blank) (keyArgs t u)) :
    run post s x 120 2 (keyNarrow a d a.keyPos .dead) (savedTags 4) := by
  refine selectKey h bound ?_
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
  keyWrite a d
    [slot .unit, blank, keySlice a, .dead, .dead] blank

private abbrev argTags (t u v : Nat) := (keyArgs t u).set 280 (tag v)

private theorem fill (h : Running d (src a) page s x)
    (owner : Owner x u) (reader : (x.path 3).reader v)
    (bound : a.keyPos + a.key.length ≤ page.length)
    (next : ∀ y, let p := LeafEdit.write page a.keyPos a.key
      Running d (src a) p (update s p) y →
      run post (update s p) y 124 0 (written a d) (keyPick t)) :
    run post s x 123 5 (keyPlace a d (slot (arg 3 a.key)))
      (argTags t u v) := by
  refine h.copy owner (.inr reader) (keySource h) (by decide) bound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro y p live _
  refine runEq (s := (update s p)) (x := y) (next y live) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev wroteKey (a : Plan) (d : Data) :=
  afterKey a a.keyPos (at281 (views d 5))

private theorem release
    (next : run post s x 124 4 (wroteKey a d) (savedTags 5)) :
    run post s x 124 0 (written a d) (keyPick t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem write (h : Running d (src a) page s x)
    (owner : Owner x u) (bound : a.keyPos + a.key.length ≤ page.length)
    (next : ∀ y, let p := LeafEdit.write page a.keyPos a.key
      Running d (src a) p (update s p) y →
      run post (update s p) y 124 4 (wroteKey a d) (savedTags 5)) :
    run post s x 123 4 (keyPlace a d blank) (keyArgs t u) := by
  have small := Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
    (Nat.lt_of_le_of_lt bound h.small)
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafSlice.refDeref h.valid (.inr (keyTag h))
      (LeafTypes.sliceRef (keySource h) small) rfl rfl rfl)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y ok more active
  have hy := h.extend ok more
  have go := fill (post := post) (s := s) (t := t) hy (owner.extend more)
    active bound fun z hz => release (next z hz)
  refine runEq (s := s) (x := y) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem copyKey (h : Running d (src a) page s x)
    (small : a.endKey < 4294967296) (size : a.key.length ≤ a.endKey)
    (cap : a.endKey ≤ page.length)
    (next : ∀ y, let p := LeafEdit.write page a.keyPos a.key
      Running d (src a) p (update s p) y →
      run post (update s p) y 124 4 (wroteKey a d) (savedTags 5)) :
    run post s x 116 4 (shiftedKey a d) (savedTags 4) := by
  have bound : a.keyPos + a.key.length ≤ page.length :=
    Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel size)) cap
  exact keepKeyEnd h small size fun y hy =>
    placeKey hy bound fun z t u hz own =>
      write (t := t) hz own bound next

end InsertTail
