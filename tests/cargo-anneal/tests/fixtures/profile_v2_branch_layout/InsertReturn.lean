-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertCleanup
import EditReturn

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open EditTail (idle blank)
open LeafInput (arg)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

open KeyTable (joined copies)
variable {b : Bool}

private abbrev tables (a : Plan) (d : Data) (b : Bool) :=
  afterKey a (a.keyTarget - a.keySlot) (at281 (lastViews d b))

private abbrev payload (a : Plan) (d : Data) (b : Bool) :=
  afterValueRange a (a.keyTarget - a.keySlot)
    (idle 11 (blank :: idle 10 (blank :: .dead :: at250 (lastViews d b))))

private abbrev oldCount (a : Plan) (d : Data) (b : Bool) :=
  prefixSlots a (idle 2 (blank :: idle 12 (tail (lastViews d b))))

private abbrev returned (a : Plan) (rest : Slots) :=
  slot .unit :: slot (.ptr LeafInput.builder) :: slot (word a.i) ::
    slot (arg 3 a.key) :: slot (arg 4 a.val) :: rest

private abbrev temps (d : Data) (b : Bool) :=
  blank :: idle 12 (tail (lastViews d b))

private abbrev widths (a : Plan) (d : Data) (b : Bool) :=
  returned a (idle 46 (blank :: idle 3 (blank :: idle 32 (
    slot (word a.n) :: .dead :: slot (word a.keyEnd) ::
    idle 6 (slot (word a.valEnd) :: idle 98 (temps d b))))))

private abbrev ends (a : Plan) (d : Data) (b : Bool) :=
  returned a (idle 46 (blank :: idle 144 (temps d b)))

private abbrev done (a : Plan) (d : Data) (b : Bool) :=
  returned a (idle 191 (temps d b))

private theorem discardTableCursors
    (next : run post s x 187 7 (tables a d b) (lastTags d b)) :
    run post s x 187 3 (finalSlots a d b) (lastTags d b) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) rfl)))

private theorem discardPayloadCursors
    (next : run post s x 187 11 (payload a d b) (lastTags d b)) :
    run post s x 187 7 (tables a d b) (lastTags d b) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) rfl)))

private theorem discardEndOffsets
    (next : run post s x 187 15 (oldCount a d b) (lastTags d b)) :
    run post s x 187 11 (payload a d b) (lastTags d b) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) rfl)))

private theorem discardLengths
    (next : run post s x 187 19 (widths a d b) (lastTags d b)) :
    run post s x 187 15 (oldCount a d b) (lastTags d b) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) rfl)))

private theorem discardBounds
    (next : run post s x 187 23 (ends a d b) (lastTags d b)) :
    run post s x 187 19 (widths a d b) (lastTags d b) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) rfl)))

private theorem discardAccessors
    (next : run post s x 187 24 (done a d b) (lastTags d b)) :
    run post s x 187 23 (ends a d b) (lastTags d b) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private theorem append {ls : Slots} {s z : StateTb}
    (done : tbRetireSlots s ls = .ok z) (rs : Slots) :
    tbRetireSlots s (ls ++ rs) = tbRetireSlots z rs := by
  induction ls generalizing s with
  | nil =>
    rw [tbRetireSlots] at done
    cases done
    rfl
  | cons l ls ih =>
    simp only [List.cons_append, tbRetireSlots] at done ⊢
    cases eq : deallocateLocalTb s l with
    | error e => rw [eq] at done; cases done
    | ok s' =>
      rw [eq] at done
      exact ih done

private theorem partClean {z : StateTb} {ls : Slots} (n : Nat)
    (head : tbRetireSlots z (ls.take n) = .ok z)
    (rest : tbRetireSlots z (ls.drop n) = .ok z) :
    tbRetireSlots z ls = .ok z := by
  have eq := append head (ls.drop n)
  rw [List.take_append_drop, rest] at eq
  exact eq

private theorem clean (a : Plan) (d : Data) (b : Bool) (z : StateTb) :
    tbRetireSlots z (done a d b) = .ok z := by
  refine partClean 120 rfl (partClean 120 rfl (partClean 120 rfl ?_))
  unfold done temps lastViews valCache
  cases b <;> cases d.vw.isNone <;> rfl

theorem finish (h : Running d (src a) page s x) (b : Bool) :
    run (EditReturn.post (EditInput.caller page d.bs (src a)))
      s x 180 0 (joined a d b) (heldTags d (copies b)) := by
  refine cleanup (discardTableCursors (discardPayloadCursors ?_))
  refine discardEndOffsets (discardLengths (discardBounds (discardAccessors ?_)))
  exact EditReturn.finish h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (clean a d b)

end InsertTail
