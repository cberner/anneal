-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertPlaceValueTable
import InsertOffsets

namespace InsertTail.ValueTable
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {t u : Nat}

abbrev target (a : Plan) (d : Data) (xs buf : Slots) :=
  valueTableArm a (a.valTarget - 4) (slot .unit :: blank :: .dead :: .dead ::
    blank :: (xs ++ idle 4 (blank :: (buf ++ temp359 (at365 (views d 7))))))

abbrev stamp (a : Plan) (d : Data) (buf : Slots) :=
  target a d [slot .unit, valueTableSlice a, valueTableSlice a,
    .dead, .dead] buf

private theorem prepare
    (next : run post s x 148 6 (stamp a d [blank, blank, blank, .dead, .dead])
      (valueTableArgs t u)) :
    run post s x 148 3 (valueTablePlace a d) (valueTableArgs t u) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private abbrev input (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, blank, slot (WriterArray.u32 a.endValue)]

private theorem load (small : a.endValue < 4294967296)
    (next : run post s x 148 9 (input a d) (valueTableArgs t u)) :
    run post s x 148 6 (stamp a d [blank, blank, blank, .dead, .dead])
      (valueTableArgs t u) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (WriterArray.u32_ok small)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

abbrev encoded (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, slot (arrayVal (little 4 a.endValue)), .dead]

theorem encode (small : a.endValue < 4294967296)
    (next : run post s x 149 1 (encoded a d) (valueTableArgs t u)) :
    run post s x 148 3 (valueTablePlace a d) (valueTableArgs t u) := by
  refine prepare (load small ?_)
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (WriterArray.intToLeBytes _ _ small) rfl (WriterArray.array_ok _)
    (putLive rfl rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

end InsertTail.ValueTable

namespace InsertTail.ValueTable
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat} {id q : Nat}
open WriterSpill (allocation)

abbrev numBytes (a : Plan) := little 4 a.endValue

abbrev buf (a : Plan) (id : Nat) :=
  allocation id ⟨4, 0⟩ (storage (numBytes a))

abbrev refs (t u q : Nat) := (valueTableArgs t u).set 356 (tag q)

abbrev heldSlots (a : Plan) (d : Data) (id : Nat) (dest : LocalSlot) :=
  stamp a d [blank, dest, addr id, .indirect ⟨id, 0⟩, .dead]

private theorem hold (h : Running d (src a) page s x) (owner : Owner x u)
    (next : ∀ st y, let id := s.mem.nextAllocId
      Running d (src a) page st y [buf a id] → Owner y u →
      Held y st (buf a id) x.next → (y.path id).reader (x.next + 1) →
      run post st y 149 2 (heldSlots a d id blank) (refs t u (x.next + 1))) :
    run post s x 149 1 (encoded a d) (valueTableArgs t u) := by
  have len : (numBytes a).length = 4 := rfl
  let st := WriterSpill.state s x.next ⟨4, 0⟩ (storage (numBytes a))
  refine h.hold (.array len) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y made
  have go := next st y made.running (made.owner owner) made.held made.reader
  refine runEq (s := st) (x := y) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev ptrTags (t u q v : Nat) := (refs t u q).set 355 (tag v)

theorem spill (h : Running d (src a) page s x) (owner : Owner x u)
    (next : ∀ st z v, let id := s.mem.nextAllocId
      Running d (src a) page st z [buf a id] → Owner z u →
      Held z st (buf a id) x.next → (z.path id).reader v →
      run post st z 149 3 (heldSlots a d id (addr id))
        (ptrTags t u (x.next + 1) v)) :
    run post s x 149 1 (encoded a d) (valueTableArgs t u) := by
  refine hold h owner ?_
  intro st y id live own kept reader
  have len : (numBytes a).length = 4 := rfl
  refine WriterSteps.read (x := y) (m := st.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (WriterArray.refDeref live.valid reader kept.lookup len
      (by decide) (by decide) rfl rfl rfl)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro z ok more active
  have go := next st z y.next (live.extend ok more)
    (own.extend more) (kept.extend more) active
  refine runEq (s := st) (x := z) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

end InsertTail.ValueTable

namespace InsertTail.ValueTable
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat} {id q root : Nat}
open WriterSpill (pointer)

abbrev copySlots (a : Plan) (d : Data) (id : Nat) :=
  stamp a d [slot (.slicePtr (pointer id) 4), .dead, addr id, .indirect ⟨id, 0⟩,
    .dead]

abbrev copyTags (t u q v : Nat) := (refs t u q).set 354 (tag v)

private theorem castTags (t u q v w : Nat) :
    ((((ptrTags t u q v).set 355 .none).set 354 (tag w)).set 355 .none) =
      copyTags t u q w := by
  apply grid <;> rfl

private theorem cast (h : Running d (src a) page s x [buf a id])
    (held : Held x s (buf a id) root) (reader : (x.path id).reader v)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      (y.path id).reader x.next →
      run post s y 149 5 (copySlots a d id) (copyTags t u q x.next)) :
    run post s x 149 3 (heldSlots a d id (addr id)) (ptrTags t u q v) := by
  let ls := heldSlots a d id (addr id)
  let ts := ptrTags t u q v
  let st := atFrame s {id := 1} x 1 149 3 ls ts
  have len : (numBytes a).length = 4 := rfl
  let ⟨y, step, ok, more, fresh⟩ := WriterArray.unsize
    (i := 355) (dst := 354) (tys := body_1.locals) (ls := ls) (ts := ts)
    h.valid reader held.lookup len (by decide) (by decide) rfl rfl rfl st rfl
  refine TbTrace.assign rfl rfl rfl rfl rfl step rfl
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := y) (next y ok more fresh) ?_ ?_
  · apply grid <;> rfl
  · exact castTags t u q v x.next

abbrev copied (a : Plan) (d : Data) (id : Nat) :=
  target a d [slot .unit, blank, valueTableSlice a, .dead, .dead]
    [blank, .dead, addr id, .indirect ⟨id, 0⟩, .dead]

abbrev doneTags (t q : Nat) := (valueTablePick t).set 356 (tag q)

abbrev marked (a : Plan) (page : Bytes) :=
  LeafEdit.write page (a.valTarget - 4) (numBytes a)

private theorem callTags (t u q v : Nat) :
    ((((copyTags t u q v).set 345 .none).set 354 .none).set 344 .none) =
      doneTags t q := by
  apply grid <;> rfl

theorem record (h : Running d (src a) page s x)
    (owner : Owner x u) (bound : (a.valTarget - 4) + 4 ≤ page.length)
    (next : ∀ st y, let id := s.mem.nextAllocId
      Running d (src a) (marked a page) st y [buf a id] →
      Held y st (buf a id) x.next →
      run post st y 150 0 (copied a d id) (doneTags t (x.next + 1))) :
    run post s x 149 1 (encoded a d) (valueTableArgs t u) := by
  refine spill h owner ?_
  intro st z v id live own held reader
  refine cast live held reader ?_
  intro w ok more active
  have outside : id ≠ 1 := Nat.ne_of_gt (Nat.lt_trans
    (by decide : 1 < 4) h.next)
  have saved := held.extend more
  have before := live.extend ok more
  refine before.copy (data := numBytes a) (k := (a.valTarget - 4)) (own.extend more)
    (.inr active) saved.lookup outside bound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro y page' running keeps
  let st' := update st page'
  have go := next st' y running (saved.update outside keeps page')
  refine runEq (s := st') (x := y) go ?_ ?_
  · apply grid <;> rfl
  · exact callTags t u (x.next + 1) z.next

end InsertTail.ValueTable

namespace InsertTail.ValueTable
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open EditTail (idle)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u : Nat} {id q root : Nat}

abbrev settled (a : Plan) (d : Data) :=
  target a d (idle 5 []) (idle 5 [])

private abbrev retired (a : Plan) (d : Data) (id : Nat) :=
  target a d [slot .unit, .dead, valueTableSlice a, .dead, .dead]
    [.dead, .dead, addr id, .dead, .dead]

private theorem close
    (next : run post s x 150 6 (settled a d) (savedTags 7)) :
    run post s x 150 3 (retired a d id) (doneTags t q) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem retire (h : Running d (src a) page s x [buf a id])
    (kept : Held x s (buf a id) root) (fresh : 4 < id)
    (next : ∀ st y, Running d (src a) page st y →
      run post st y 150 6 (settled a d) (savedTags 7)) :
    run post s x 150 0 (copied a d id) (doneTags t q) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine h.dead kept rfl rfl fresh rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _) ?_
  intro y live _
  let st := dispose s (buf a id)
  have ok := live.collected
  have go := close (id := id) (t := t) (q := q) (next st y ok)
  refine runEq (s := st) (x := y) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem mark (h : Running d (src a) page s x)
    (small : a.endValue < 4294967296)
    (size : 4 ≤ a.valTarget) (cap : a.valTarget ≤ page.length)
    (next : ∀ st y, Running d (src a) (marked a page) st y →
      run post st y 150 6 (settled a d) (savedTags 7)) :
    run post s x 143 1 (valueTableBranch a d) (savedTags 6) := by
  have hi : a.valTarget < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt cap h.small) (by decide)
  have bound : (a.valTarget - 4) + 4 ≤ page.length :=
    Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel size)) cap
  refine reserveValueTable size hi (placeValueTable h bound ?_)
  intro y t u hy own
  refine encode small (record hy own bound ?_)
  intro st z id hz kept
  exact retire hz kept hy.next next

end InsertTail.ValueTable

namespace InsertTail.ValueTable
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

private abbrev joined (a : Plan) (d : Data) (n : Nat) :=
  valueTableArm a (a.valTarget - a.valSlot)
    (slot .unit :: blank :: .dead :: .dead ::
      temp343 (at365 (heldViews d n)))

private theorem release
    (next : run post s x 152 2 (startTables a d) (heldTags d 0)) :
    run post s x 152 0 (joined a d 0) (heldTags d 0) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem skip (no : d.vw.isNone = false) (size : a.valSlot = 0)
    (next : run post s x 152 2 (startTables a d) (heldTags d 0)) :
    run post s x 151 1 (valueTableBranch a d) (savedTags 6) := by
  have localEq : heldViews d 0 = views d 6 := by
    unfold heldViews valCache
    rw [no]
    rfl
  have tagsEq : heldTags d 0 = savedTags 6 := by
    unfold heldTags valCacheTag
    rw [no]
    apply grid <;> rfl
  have go := release next
  unfold joined at go
  rw [size, localEq, tagsEq] at go
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine steps 1 rfl ?_
  refine runEq (s := s) (x := x) go ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private theorem store (yes : d.vw.isNone = true) (size : a.valSlot = 4)
    (next : run post s x 152 2 (startTables a d) (heldTags d 0)) :
    run post s x 150 6 (settled a d) (savedTags 7) := by
  have localEq : heldViews d 0 = views d 7 := by
    unfold heldViews valCache
    rw [yes]
    rfl
  have tagsEq : heldTags d 0 = savedTags 7 := by
    unfold heldTags valCacheTag
    rw [yes]
    apply grid <;> rfl
  have go := release next
  unfold joined at go
  rw [size, localEq, tagsEq] at go
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine steps 1 rfl ?_
  refine runEq (s := s) (x := x) go ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

abbrev placed (a : Plan) (d : Data) (page : Bytes) :=
  LeafEdit.write page (a.valTarget - a.valSlot)
    (LeafEdit.pointer d.vw a.endValue)

theorem fill (h : Running d (src a) page s x)
    (slotSize : a.valSlot = LeafEdit.slot d.vw)
    (small : a.endValue < 4294967296)
    (size : a.valSlot ≤ a.valTarget) (cap : a.valTarget ≤ page.length)
    (next : ∀ st y, Running d (src a) (placed a d page) st y →
      run post st y 152 2 (startTables a d) (heldTags d 0)) :
    run post s x 141 4 (shiftedValueTable a d) (savedTags 6) := by
  refine testValueTable h ?_ ?_
  · intro y hy yes
    have fixed : d.vw.isSome = false := by
      cases eq : d.vw
      · rfl
      · rw [eq] at yes
        cases yes
    have width : a.valSlot = 4 := by
      unfold LeafEdit.slot offsetBytes at slotSize
      rw [fixed] at slotSize
      exact slotSize
    have eq : placed a d page = marked a page := by
      unfold placed LeafEdit.pointer
      rw [fixed, width]
      rfl
    rw [width] at size
    refine mark hy small size cap ?_
    intro st z hz
    rw [← eq] at hz
    exact store yes width (next st z hz)
  · intro y hy no
    have fixed : d.vw.isSome = true := by
      cases eq : d.vw
      · rw [eq] at no
        cases no
      · rfl
    have width : a.valSlot = 0 := by
      unfold LeafEdit.slot offsetBytes at slotSize
      rw [fixed] at slotSize
      exact slotSize
    have eq : placed a d page = page := by
      simp only [placed, LeafEdit.pointer, fixed, ite_true, LeafEdit.write,
        List.length_nil, Nat.add_zero, List.append_nil, List.take_append_drop]
    rw [← eq] at hy
    exact skip no width (next s y hy)

end InsertTail.ValueTable
