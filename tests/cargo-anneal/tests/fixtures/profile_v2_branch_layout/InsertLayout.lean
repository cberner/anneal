-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertEncode
import EditTemp

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat} {id q : Nat}
open WriterSpill (allocation pointer)

abbrev numBytes (a : Plan) := little 2 (a.n + 1)

abbrev buf (a : Plan) (id : Nat) :=
  allocation id ⟨2, 0⟩ (storage (numBytes a))

abbrev addr (id : Nat) := slot (.ptr (pointer id))

abbrev refs (t u q : Nat) := (stampTags t u).set 204 (tag q)

abbrev heldSlots (a : Plan) (d : Data) (id : Nat) (dest : LocalSlot) :=
  stamp a d [blank, dest, addr id, .indirect ⟨id, 0⟩, .dead, .dead, .dead]

private theorem hold (h : Running d (src a) d.page s x) (owner : Owner x u)
    (next : ∀ st y, let id := s.mem.nextAllocId
      Running d (src a) d.page st y [buf a id] → Owner y u →
      Held y st (buf a id) x.next → (y.path id).reader (x.next + 1) →
      run post st y 97 2 (heldSlots a d id blank) (refs t u (x.next + 1))) :
    run post s x 97 1 (encoded a d) (stampTags t u) := by
  have len : (numBytes a).length = 2 := rfl
  let st := WriterSpill.state s x.next ⟨2, 0⟩ (storage (numBytes a))
  refine h.hold (.array len) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y made
  have go := next st y made.running (made.owner owner) made.held made.reader
  refine runEq (s := st) (x := y) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev ptrTags (t u q v : Nat) := (refs t u q).set 203 (tag v)

theorem spill (h : Running d (src a) d.page s x) (owner : Owner x u)
    (next : ∀ st z v, let id := s.mem.nextAllocId
      Running d (src a) d.page st z [buf a id] → Owner z u →
      Held z st (buf a id) x.next → (z.path id).reader v →
      run post st z 97 3 (heldSlots a d id (addr id))
        (ptrTags t u (x.next + 1) v)) :
    run post s x 97 1 (encoded a d) (stampTags t u) := by
  refine hold h owner ?_
  intro st y id live own kept reader
  have len : (numBytes a).length = 2 := rfl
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

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat} {id q root : Nat}
open WriterSpill (pointer)

abbrev copySlots (a : Plan) (d : Data) (id : Nat) :=
  stamp a d [slot (.slicePtr (pointer id) 2), .dead, addr id, .indirect ⟨id, 0⟩,
    .dead, .dead, .dead]

abbrev copyTags (t u q v : Nat) := (refs t u q).set 202 (tag v)

private theorem cast (h : Running d (src a) d.page s x [buf a id])
    (held : Held x s (buf a id) root) (reader : (x.path id).reader v)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      (y.path id).reader x.next →
      run post s y 97 5 (copySlots a d id) (copyTags t u q x.next)) :
    run post s x 97 3 (heldSlots a d id (addr id)) (ptrTags t u q v) := by
  let ls := heldSlots a d id (addr id)
  let ts := ptrTags t u q v
  let st := atFrame s {id := 1} x 1 97 3 ls ts
  have len : (numBytes a).length = 2 := rfl
  let ⟨y, step, ok, more, fresh⟩ := WriterArray.unsize
    (i := 203) (dst := 202) (tys := body_1.locals) (ls := ls) (ts := ts)
    h.valid reader held.lookup len (by decide) (by decide) rfl rfl rfl st rfl
  refine TbTrace.assign rfl rfl rfl rfl rfl step rfl
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := y) (next y ok more fresh) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev copied (a : Plan) (d : Data) (id : Nat) :=
  head a ([slot .unit, blank, slot (part 2 2), .dead, .dead, blank, .dead,
    addr id, .indirect ⟨id, 0⟩, .dead, .dead, .dead] ++ scratch d)

abbrev doneTags (t q : Nat) := (indexedTags t).set 204 (tag q)

abbrev pageWithCount (a : Plan) (d : Data) :=
  LeafEdit.write d.page 2 (numBytes a)

theorem record (h : Running d (src a) d.page s x)
    (owner : Owner x u) (bound : 4 ≤ d.page.length)
    (next : ∀ st y, let id := s.mem.nextAllocId
      Running d (src a) (pageWithCount a d) st y [buf a id] →
      Held y st (buf a id) x.next →
      run post st y 98 0 (copied a d id) (doneTags t (x.next + 1))) :
    run post s x 97 1 (encoded a d) (stampTags t u) := by
  refine spill h owner ?_
  intro st z v id live own held reader
  refine cast live held reader ?_
  intro w ok more active
  have outside : id ≠ 1 := Nat.ne_of_gt (Nat.lt_trans
    (by decide : 1 < 4) h.next)
  have saved := held.extend more
  have before := live.extend ok more
  refine before.copy (data := numBytes a) (k := 2) (own.extend more)
    (.inr active) saved.lookup outside bound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro y page' running keeps
  let st' := update st page'
  have go := next st' y running (saved.update outside keeps page')
  refine runEq (s := st') (x := y) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open EditTail (idle)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u : Nat} {id q root : Nat}

abbrev counted (a : Plan) (d : Data) :=
  head a (idle 12 (scratch d))

private abbrev retired (a : Plan) (d : Data) (id : Nat) :=
  head a ([slot .unit, .dead, slot (part 2 2), .dead, .dead, .dead, .dead,
    addr id, .dead, .dead, .dead, .dead] ++ scratch d)

private theorem close
    (next : run post s x 98 6 (counted a d) savedRef) :
    run post s x 98 3 (retired a d id) (doneTags t q) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem retire (h : Running d (src a) page s x [buf a id])
    (kept : Held x s (buf a id) root) (fresh : 4 < id)
    (next : ∀ st y, Running d (src a) page st y →
      run post st y 98 6 (counted a d) savedRef) :
    run post s x 98 0 (copied a d id) (doneTags t q) := by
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

theorem writeCount (h : Running d (src a) d.page s x)
    (tip : (x.path 1).tip = 2) (small : a.n + 1 < 65536)
    (bound : 4 ≤ d.page.length)
    (next : ∀ st y, Running d (src a) (pageWithCount a d) st y →
      run post st y 98 6 (counted a d) savedRef) :
    run post s x 81 7 (slots a) tags := by
  refine select h tip small bound ?_
  intro y t u hy own
  refine encode small (record hy own bound ?_)
  intro st z id hz kept
  exact retire hz kept hy.next next

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {d : Data} {a : Plan} {page : Bytes}

abbrev Plan.beforeValue (a : Plan) := a.valStart + a.keySlot + a.valSlot
abbrev Plan.endValue (a : Plan) :=
  a.beforeValue + a.key.length + a.val.length

abbrev at209 (a : Plan) (rest : Slots) := head a (idle 12 rest)

abbrev at224 (rest : Slots) :=
  temp224 (temp250 (temp281 (temp299 (temp343 (temp365 (temp382 (
    temp421 rest)))))))

abbrev top (a : Plan) (n : Nat) (rest : Slots) :=
  at209 a (slot (word n) :: idle 5 (blank :: .dead :: blank ::
    .dead :: .dead :: blank :: .dead :: .dead :: blank :: rest))

abbrev first (d : Data) :=
  at224 (slot (view d.page) :: List.replicate 18 blank)

theorem keySource (h : Running d (src a) page s x) :
    findAllocation 3 s.mem.allocations =
      some ⟨3, 0, .shared, storage a.key, true⟩ := by
  let ⟨_, _, eq⟩ := h.allocs
  rw [eq]
  rfl

theorem valSource (h : Running d (src a) page s x) :
    findAllocation 4 s.mem.allocations =
      some ⟨4, 0, .shared, storage a.val, true⟩ := by
  let ⟨_, _, eq⟩ := h.allocs
  rw [eq]
  rfl

theorem keyTag (h : Running d (src a) page s x) : (x.path 3).reader 6 :=
  h.shared 3 (by decide) (by decide : 3 ≤ 4)

theorem valTag (h : Running d (src a) page s x) : (x.path 4).reader 7 :=
  h.shared 4 (by decide) (by decide : 4 ≤ 4)

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open EditTail (idle blank)

variable {d : Data} {a : Plan} {page : Bytes}

-- Locals 464 through 472 cache the page pointer at successive borrows.
abbrev views (d : Data) (n : Nat) :=
  List.replicate n (slot (view d.page)) ++ List.replicate (19 - n) blank

abbrev savedTags (n : Nat) : TbTrace.Tags :=
  .none :: tag 5 :: .none :: tag 6 :: tag 7 :: List.replicate 459 .none ++
    List.replicate n (tag 2) ++ List.replicate (19 - n) .none

-- Retain the live prefix and describe each instruction group by its
-- scratch locals. A later copy can reuse earlier ends and ranges.
abbrev at250 (rest : Slots) :=
  temp250 (temp281 (temp299 (temp343 (temp365 (temp382 (
    temp421 rest))))))

abbrev at281 (rest : Slots) :=
  temp281 (temp299 (temp343 (temp365 (temp382 (temp421 rest)))))

abbrev at299 (rest : Slots) :=
  temp299 (temp343 (temp365 (temp382 (temp421 rest))))

abbrev at365 (rest : Slots) := temp365 (temp382 (temp421 rest))

abbrev afterValueRange (a : Plan) (n : Nat) (rest : Slots) :=
  top a n (slot (word a.valStart) :: slot (word a.valEnd) :: rest)

abbrev afterValue (a : Plan) (n : Nat) (rest : Slots) :=
  afterValueRange a n (idle 6 (slot (WriterArray.u32 a.endValue) ::
    idle 4 (blank :: idle 10 (blank :: .dead :: rest))))

abbrev afterKeyRange (a : Plan) (n : Nat) (rest : Slots) :=
  afterValue a n (slot (word a.keyStart) :: slot (word a.valStart) ::
    idle 3 (blank :: blank :: rest))

abbrev Plan.valPos (a : Plan) := a.endValue - a.val.length
abbrev Plan.endKey (a : Plan) := a.valPos - (a.valStart - a.keyStart)
abbrev Plan.keyPos (a : Plan) := a.endKey - a.key.length

abbrev afterKey (a : Plan) (n : Nat) (rest : Slots) :=
  afterKeyRange a n (idle 6 (slot (WriterArray.u32 a.endKey) ::
    idle 4 (blank :: idle 10 (blank :: .dead :: rest))))

abbrev Plan.valCell (a : Plan) := 4 + a.keySlot * a.n + a.valSlot * a.i
abbrev Plan.keyCell (a : Plan) := 4 + a.keySlot * a.i
abbrev Plan.valTarget (a : Plan) := a.keyPos - (a.keyStart - a.valCell)
abbrev Plan.keyTarget (a : Plan) :=
  a.valTarget - a.valSlot - (a.valCell - a.keyCell)

abbrev afterValCell (a : Plan) (n : Nat) (rest : Slots) :=
  afterKey a n (slot (word a.valCell) :: idle 4 (blank :: blank ::
    idle 3 (blank :: blank :: slot (word a.keyStart) ::
      idle 3 (blank :: blank :: rest))))

abbrev afterValTable (a : Plan) (n : Nat) (rest : Slots) :=
  afterValCell a n (idle 44 (blank :: idle 9 (blank :: idle 5 rest)))

abbrev afterKeyCell (a : Plan) (n : Nat) (rest : Slots) :=
  afterValTable a n (slot (word a.keyCell) :: idle 3 (blank :: blank ::
    slot (word a.valCell) :: idle 4 (blank :: blank ::
      idle 3 (blank :: blank :: idle 3 (blank :: blank :: rest)))))

abbrev withinRange (start stop : Nat) :=
  slot (.range (UInt64.ofNat start) (UInt64.ofNat stop))

structure Fits (page : Bytes) (i j k : Nat) : Prop where
  order : i ≤ j
  stop : j ≤ page.length
  room : k + (j - i) ≤ page.length

end InsertTail
