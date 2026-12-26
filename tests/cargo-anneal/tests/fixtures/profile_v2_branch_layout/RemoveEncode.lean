-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemoveFrame
import WriterOverflow
import WriterArray
import EditSigned

-- Check the collection and offset loops, bulk count and compaction
-- before compiling the single removal's 376-local copy sequence.
import BulkKeys
import BulkScan
import BulkProofs
import CompactProofs

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}

abbrev head (a : Plan) (last : Slots) :=
  prefixSlots a (slot (word (a.n - 1)) :: .dead :: blank :: last)

abbrev countStart (a : Plan) :=
  head a (idle 12 (tail (List.replicate 12 blank)))

abbrev countPage (a : Plan) (d : Data) :=
  head a (slot .unit :: blank :: blank :: slot (view d.page) :: idle 8
    (tail (blank :: slot (view d.page) :: List.replicate 10 blank)))

abbrev savedRef := tags.set 365 (tag 2)
abbrev countTags (t : Nat) := savedRef.set 145 (tag t)

theorem pageLoan (h : Running d .none d.page s x)
    (tip : (x.path 1).tip = 2)
    (next : ∀ y t, Running d .none d.page s y → Owner y t →
      run post s y 67 8 (countPage a d) (countTags t)) :
    run post s x 67 2 (countStart a) tags := by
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
  refine runEq (s := s) (x := z) (bb := 67) (stmt := 8)
    (next z y.next hz full) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

end RemoveTail

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {a : Plan}

private abbrev dec (a : Plan) :=
  prefixSlots a (blank :: slot (word a.n) :: blank :: idle 12
    (tail (List.replicate 12 blank)))

private theorem ready (count : a.n < 2 ^ 64)
    (next : run post s x 52 10 (dec a) tags) :
    run post s x 52 7 (slots a) tags := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok count)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem decrement (pos : 1 ≤ a.n) (small : a.n < 65536)
    (next : run post s x 67 2 (countStart a) tags) :
    run post s x 52 7 (slots a) tags := by
  have count := Nat.lt_trans small (by decide : 65536 < 2 ^ 64)
  have fit := Nat.lt_of_le_of_lt (Nat.sub_le a.n 1) count
  refine ready count ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub count (by decide : 1 < 2 ^ 64) pos))
    (pair_ok fit) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

end RemoveTail

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat}

abbrev scratch (d : Data) :=
  tail (blank :: slot (view d.page) :: List.replicate 10 blank)

abbrev countArgs (a : Plan) (d : Data) (view range : LocalSlot) :=
  head a (slot .unit :: blank :: blank :: view :: range :: idle 7 (scratch d))

abbrev indexed (a : Plan) (d : Data) :=
  head a (slot .unit :: blank :: slot (part 2 2) ::
    blank :: blank :: idle 7 (scratch d))

abbrev indexedTags (t : Nat) := savedRef.set 144 (tag t)

private theorem range (next : run post s x 67 10
    (countArgs a d (slot (view d.page)) (slot (.range 2 4))) (countTags t)) :
    run post s x 67 8 (countPage a d) (countTags t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem index (h : Running d .none d.page s x)
    (owner : Owner x t) (bound : 4 ≤ d.page.length)
    (next : ∀ y u, Running d .none d.page s y → Owner y u →
      run post s y 68 0 (indexed a d) (indexedTags u)) :
    run post s x 67 10 (countArgs a d (slot (view d.page))
      (slot (.range 2 4))) (countTags t) := by
  let moved := ((countTags t).set 145 .none).set 146 .none
  refine h.index (k := 2) (n := 2)
    (us := fun u => moved.set 144 (tag u)) owner bound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (fun _ => putLive rfl rfl) ?_
  intro y u hy own _
  refine runEq (s := s) (x := y) (next y u hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev stamp (a : Plan) (d : Data) (args : Slots) :=
  head a (slot .unit :: slot (part 2 2) :: slot (part 2 2) ::
    .dead :: .dead :: (args ++ scratch d))

abbrev stampTags (t u : Nat) := (indexedTags t).set 143 (tag u)

private theorem borrow (h : Running d .none d.page s x)
    (owner : Owner x t) (bound : 4 ≤ d.page.length)
    (next : ∀ y u, Running d .none d.page s y → Owner y u →
      run post s y 68 3 (stamp a d (idle 7 [])) (stampTags t u)) :
    run post s x 68 0 (indexed a d) (indexedTags t) := by
  refine h.reborrow (k := 2) (n := 2) owner bound rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro y hy own _
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := y) (next y x.next hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem select (h : Running d .none d.page s x)
    (tip : (x.path 1).tip = 2)
    (pos : 1 ≤ a.n) (small : a.n < 65536) (bound : 4 ≤ d.page.length)
    (next : ∀ y t u, Running d .none d.page s y → Owner y u →
      run post s y 68 3 (stamp a d (idle 7 [])) (stampTags t u)) :
    run post s x 52 7 (slots a) tags := by
  refine decrement pos small (pageLoan h tip ?_)
  intro y t hy own
  exact range (index hy own bound fun z u hz oz => borrow hz oz bound
    fun w v hw ow => next w u v hw ow)

end RemoveTail

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {t u : Nat}

private abbrev buffer (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, blank, blank, blank, .dead]

private abbrev before (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, blank, blank, blank, slot (word (a.n - 1))]

private abbrev after (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, blank, slot (WriterArray.half (a.n - 1)),
    blank, .dead]

abbrev encoded (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, slot (arrayVal (little 2 (a.n - 1))),
    .dead, .dead, .dead]

private theorem storage
    (next : run post s x 68 9 (buffer a d) (stampTags t u)) :
    run post s x 68 3 (stamp a d (idle 7 [])) (stampTags t u) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem countArg (small : a.n - 1 < 65536)
    (next : run post s x 68 11 (before a d) (stampTags t u)) :
    run post s x 68 9 (buffer a d) (stampTags t u) := by
  have fit := Nat.lt_trans small (by decide : 65536 < 2 ^ 64)
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem narrow (small : a.n - 1 < 65536)
    (next : run post s x 70 0 (after a d) (stampTags t u)) :
    run post s x 68 11 (before a d) (stampTags t u) := by
  have ok := SharedArray.int_ok .i16 small
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (WriterArray.count _ _ small) rfl
    (EditSigned.result_ok ok) (putLive rfl rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (EditSigned.resultUnwrap _ _ ok rfl) rfl ok (putLive rfl rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))))

theorem encode (small : a.n - 1 < 65536)
    (next : run post s x 71 1 (encoded a d) (stampTags t u)) :
    run post s x 68 3 (stamp a d (idle 7 [])) (stampTags t u) := by
  refine storage (countArg small (narrow small ?_))
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (WriterArray.countBytes _ _ small) rfl
    (SharedArray.array_ok _ _) (putLive rfl rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

end RemoveTail
