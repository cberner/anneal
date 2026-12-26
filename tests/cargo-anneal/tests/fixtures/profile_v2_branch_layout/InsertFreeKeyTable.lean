-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertPlaceKeyTable
import WriterClear

namespace InsertTail.KeyTable
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {t u : Nat}

abbrev target (a : Plan) (d : Data) (xs buf : Slots) :=
  keyTableArm a (a.keyTarget - 4) (slot .unit :: blank :: .dead :: .dead ::
    blank :: (xs ++ idle 4 (blank :: (buf ++ idle 28 (heldViews d 2)))))

abbrev stamp (a : Plan) (d : Data) (buf : Slots) :=
  target a d [slot .unit, keyTableSlice a, keyTableSlice a,
    .dead, .dead] buf

private theorem prepare
    (next : run post s x 176 6 (stamp a d [blank, blank, blank, .dead, .dead])
      (keyTableArgs d t u)) :
    run post s x 176 3 (keyTablePlace a d) (keyTableArgs d t u) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private abbrev input (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, blank, slot (WriterArray.u32 a.endKey)]

private theorem load (small : a.endKey < 4294967296)
    (next : run post s x 176 9 (input a d) (keyTableArgs d t u)) :
    run post s x 176 6 (stamp a d [blank, blank, blank, .dead, .dead])
      (keyTableArgs d t u) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (WriterArray.u32_ok small)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

abbrev encoded (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, slot (arrayVal (little 4 a.endKey)), .dead]

theorem encode (small : a.endKey < 4294967296)
    (next : run post s x 177 1 (encoded a d) (keyTableArgs d t u)) :
    run post s x 176 3 (keyTablePlace a d) (keyTableArgs d t u) := by
  refine prepare (load small ?_)
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (WriterArray.intToLeBytes _ _ small) rfl (WriterArray.array_ok _)
    (putLive rfl rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

end InsertTail.KeyTable

namespace InsertTail.KeyTable
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat} {id q : Nat}
open WriterSpill (allocation)

abbrev numBytes (a : Plan) := little 4 a.endKey

abbrev buf (a : Plan) (id : Nat) :=
  allocation id ⟨4, 0⟩ (storage (numBytes a))

abbrev refs (d : Data) (t u q : Nat) := (keyTableArgs d t u).set 433 (tag q)

abbrev heldSlots (a : Plan) (d : Data) (id : Nat) (dest : LocalSlot) :=
  stamp a d [blank, dest, addr id, .indirect ⟨id, 0⟩, .dead]

private theorem hold (h : Running d (src a) page s x) (owner : Owner x u)
    (next : ∀ st y, let id := s.mem.nextAllocId
      Running d (src a) page st y [buf a id] → Owner y u →
      Held y st (buf a id) x.next → (y.path id).reader (x.next + 1) →
      run post st y 177 2 (heldSlots a d id blank) (refs d t u (x.next + 1))) :
    run post s x 177 1 (encoded a d) (keyTableArgs d t u) := by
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

abbrev ptrTags (d : Data) (t u q v : Nat) := (refs d t u q).set 432 (tag v)

theorem spill (h : Running d (src a) page s x) (owner : Owner x u)
    (next : ∀ st z v, let id := s.mem.nextAllocId
      Running d (src a) page st z [buf a id] → Owner z u →
      Held z st (buf a id) x.next → (z.path id).reader v →
      run post st z 177 3 (heldSlots a d id (addr id))
        (ptrTags d t u (x.next + 1) v)) :
    run post s x 177 1 (encoded a d) (keyTableArgs d t u) := by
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

end InsertTail.KeyTable

namespace InsertTail.KeyTable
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

abbrev copyTags (d : Data) (t u q v : Nat) := (refs d t u q).set 431 (tag v)

private theorem castTags (t u q v w : Nat) :
    ((((ptrTags d t u q v).set 432 .none).set 431 (tag w)).set 432 .none) =
      copyTags d t u q w :=
  castLocal (ts := refs d t u q) (i := 432) (j := 431) rfl (by decide) v w

private theorem cast (h : Running d (src a) page s x [buf a id])
    (held : Held x s (buf a id) root) (reader : (x.path id).reader v)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      (y.path id).reader x.next →
      run post s y 177 5 (copySlots a d id) (copyTags d t u q x.next)) :
    run post s x 177 3 (heldSlots a d id (addr id)) (ptrTags d t u q v) := by
  let ls := heldSlots a d id (addr id)
  let ts := ptrTags d t u q v
  let st := atFrame s {id := 1} x 1 177 3 ls ts
  have len : (numBytes a).length = 4 := rfl
  let ⟨y, step, ok, more, fresh⟩ := WriterArray.unsize
    (i := 432) (dst := 431) (tys := body_1.locals) (ls := ls) (ts := ts)
    h.valid reader held.lookup len (by decide) (by decide) rfl rfl rfl st rfl
  refine TbTrace.assign rfl rfl rfl rfl rfl step rfl
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := y) (next y ok more fresh) ?_ ?_
  · apply grid <;> rfl
  · exact castTags t u q v x.next

abbrev copied (a : Plan) (d : Data) (id : Nat) :=
  target a d [slot .unit, blank, keyTableSlice a, .dead, .dead]
    [blank, .dead, addr id, .indirect ⟨id, 0⟩, .dead]

abbrev doneTags (d : Data) (t q : Nat) := (keyTablePick d t).set 433 (tag q)

abbrev marked (a : Plan) (page : Bytes) :=
  LeafEdit.write page (a.keyTarget - 4) (numBytes a)

private theorem callTags (t u q v : Nat) :
    ((((copyTags d t u q v).set 422 .none).set 431 .none).set 421 .none) =
      doneTags d t q :=
  copyLocals (ts := keyTablePick d t) (i := 422) (j := 433) (k := 431)
    (r := 421) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) u q v

theorem record (h : Running d (src a) page s x)
    (owner : Owner x u) (bound : (a.keyTarget - 4) + 4 ≤ page.length)
    (next : ∀ st y, let id := s.mem.nextAllocId
      Running d (src a) (marked a page) st y [buf a id] →
      Held y st (buf a id) x.next →
      run post st y 178 0 (copied a d id) (doneTags d t (x.next + 1))) :
    run post s x 177 1 (encoded a d) (keyTableArgs d t u) := by
  refine spill h owner ?_
  intro st z v id live own held reader
  refine cast live held reader ?_
  intro w ok more active
  have outside : id ≠ 1 := Nat.ne_of_gt (Nat.lt_trans
    (by decide : 1 < 4) h.next)
  have saved := held.extend more
  have before := live.extend ok more
  refine before.copy (data := numBytes a) (k := (a.keyTarget - 4)) (own.extend more)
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

end InsertTail.KeyTable

namespace InsertTail.KeyTable
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open EditTail (idle)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u : Nat} {id q root : Nat}

abbrev settled (a : Plan) (d : Data) :=
  target a d (idle 5 []) (idle 5 [])

private abbrev retired (a : Plan) (d : Data) (id : Nat) :=
  target a d [slot .unit, .dead, keyTableSlice a, .dead, .dead]
    [.dead, .dead, addr id, .dead, .dead]

private theorem close
    (next : run post s x 178 6 (settled a d) (heldTags d 2)) :
    run post s x 178 3 (retired a d id) (doneTags d t q) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem retire (h : Running d (src a) page s x [buf a id])
    (kept : Held x s (buf a id) root) (fresh : 4 < id)
    (next : ∀ st y, Running d (src a) page st y →
      run post st y 178 6 (settled a d) (heldTags d 2)) :
    run post s x 178 0 (copied a d id) (doneTags d t q) := by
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
    (small : a.endKey < 4294967296)
    (size : 4 ≤ a.keyTarget) (cap : a.keyTarget ≤ page.length)
    (next : ∀ st y, Running d (src a) (marked a page) st y →
      run post st y 178 6 (settled a d) (heldTags d 2)) :
    run post s x 171 1 (keyTableBranch a d) (heldTags d 1) := by
  have hi : a.keyTarget < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt cap h.small) (by decide)
  have bound : (a.keyTarget - 4) + 4 ≤ page.length :=
    Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel size)) cap
  refine reserveKeyTable size hi (placeKeyTable h bound ?_)
  intro y t u hy own
  refine encode small (record hy own bound ?_)
  intro st z id hz kept
  exact retire hz kept hy.next next

end InsertTail.KeyTable
